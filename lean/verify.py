#!/usr/bin/env python3
"""Offline, sequential clean build and kernel replay. Requires Python 3.10+."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import tarfile
import tempfile
import time

ROOT = Path(__file__).resolve().parent
INSTALL = Path.home() / ".local/share/left-to-solve"
LOCK = json.loads((ROOT / "lock.json").read_text())
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {"Deletion.Frame.extension", "Deletion.lazebnik_upper",
            "Deletion.lazebnik_prime_power", "Deletion.lazebnik_deletion",
            "Deletion.checked_upper", "Deletion.checked_sharp", "Deletion.checked_delete",
            "Deletion.lazebnik_absolute", "Deletion.lazebnik_field",
            "Deletion.samples", "ErdosC4.erdosUpper", "ErdosC4.exists_graph_on_fin_of_primePow"}
BANNED = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|postulate|unsafe|partial|native_decide|nativeDecide|"
    r"bv_decide|implemented_by|extern|opaque|run_tac|run_cmd|elab|initialize|macro|syntax|"
    r"builtin_initialize|set_option|trustCompiler|ofReduce\w*|reduceBool|reduceNat|"
    r"addDecl|mkSorry|mkSyntheticSorry|evalExpr|evalConst|meta|unhygienic|nonrec)\b"
    r"|#(?:eval|reduce|compile|exit|run|guard_msgs)\b|\+native\b"
)
AXIOM = re.compile(r"^'([^']+)' depends on axioms: \[([^]]*)\]$")
IMPORT = re.compile(r"^import\s+([\w.]+)$", re.M)


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def digest(path):
    sha = hashlib.sha256()
    with path.open("rb") as file:
        for block in iter(lambda: file.read(1 << 20), b""):
            sha.update(block)
    return sha.hexdigest()


def utc():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def source_digests():
    return {p.name: digest(p) for p in (ROOT / "src").glob("*.lean")}


def stage_sources(work, archive):
    require(source_digests() == LOCK["project"], "Project source mismatch")
    # Copy only the declared Lean paths. No archive paths are extracted directly.
    for name in LOCK["project"]:
        (work / name).write_bytes((ROOT / "src" / name).read_bytes())
    (work / "ErdosC4").mkdir()
    members = set()
    with tarfile.open(archive, "r:gz") as tar:
        for item in tar:
            parts = item.name.split("/", 2)
            if len(parts) != 3 or parts[1] != "lean" or parts[2] not in LOCK["dependency"]:
                continue
            name = parts[2]
            require(item.isfile() and item.size < 1_000_000 and name not in members, name)
            with tar.extractfile(item) as f:
                (work / name).write_bytes(f.read())
            members.add(name)
    require(members == set(LOCK["dependency"]), "Missing dependency sources")
    return digest(archive)


def inspect_sources(work):
    modules = {}
    reports = set()
    for name, sha in (LOCK["project"] | LOCK["dependency"]).items():
        path = work / name
        require(digest(path) == sha, f"Source mismatch in {name}")
        text = path.read_text(encoding="utf-8")
        bad = BANNED.search(text)
        require(not bad, f"Review restricted token {bad} in {name}")
        reports.update(re.findall(r"^#print axioms ([\w.]+)$", text, re.M))
        mod = name.removesuffix(".lean").replace("/", ".")
        modules[mod] = (name, IMPORT.findall(text))

    order, active = [], set()

    def add(mod):
        if mod in order or mod.startswith("Mathlib."):
            return
        if mod == "Mathlib":
            return
        require(mod in modules and mod not in active, f"Unexpected import {mod}")
        active.add(mod)
        for dep in modules[mod][1]:
            add(dep)
        active.remove(mod)
        order.append(mod)

    add("Lazebnik")
    require(set(order) == set(modules), "Unused or missing module")
    require(REQUIRED <= reports, "Missing axiom query")
    return order, reports


def packages(root):
    libs = []
    for name, rev in LOCK["packages"].items():
        base = root / name
        actual = subprocess.check_output(["git", "-C", str(base), "rev-parse", "HEAD"],
                                         text=True, timeout=30).strip()
        require(actual == rev, f"Unexpected {name} commit {actual}")
        lib = base / ".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(str(lib))
        elif name != "Cli":
            raise SystemExit(f"No cached package for {name}")
    return libs


def tool_hashes(root):
    mac = platform.system() == "Darwin" and platform.machine() == "arm64"
    paths = LOCK["darwin_arm64"] if mac else ["bin/lean", "bin/leanchecker"]
    actual = {name: digest(root / name) for name in paths}
    if mac:
        require(actual == LOCK["darwin_arm64"], "Stock binary or shared library mismatch")
    return actual


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, default=INSTALL / "formal-conjectures/.lake/packages")
    parser.add_argument("--toolchain", type=Path, default=INSTALL / "elan/toolchains/leanprover--lean4---v4.33.1")
    parser.add_argument("--archive", type=Path, default=ROOT.parent / "sources/qly.tar.gz")
    parser.add_argument("--receipt", type=Path, required=True, help="New JSON file for a passing run")
    parser.add_argument("--keep", type=Path, help="Preserve temporary build at this new directory")
    parser.add_argument("--prepare", action="store_true", help="Check inputs only. No receipt.")
    args = parser.parse_args()
    require(not args.receipt.exists(), "Choose a new receipt path")
    require((ROOT / "lean-toolchain").read_text().strip() == LOCK["toolchain"], "Wrong lean-toolchain")
    started = utc()
    if args.keep:
        args.keep.mkdir(mode=0o700)
        build(args, args.keep.resolve(), started)
    else:
        with tempfile.TemporaryDirectory(prefix="lazebnik-") as tmp:
            build(args, Path(tmp).resolve(), started)


def build(args, work, started):
    tc = args.toolchain.resolve()
    bins = tc / "bin"
    tools = tool_hashes(tc)
    driver = digest(Path(__file__))
    lock = digest(ROOT / "lock.json")
    libs = packages(args.packages.resolve())
    archive = stage_sources(work, args.archive)
    order, queries = inspect_sources(work)
    print(f"Sources checked. {len(order)} modules and {len(queries)} axiom queries.", flush=True)
    # Repacking a Git archive can change its gzip bytes. The 12 individual
    # source hashes above are mandatory even for an exact archive match.
    print("Original archive byte match:", archive == LOCK["archive_sha256"], flush=True)
    out = work / "objects"
    out.mkdir()
    (out / "ErdosC4").mkdir()
    env = {"PATH": str(bins) + os.pathsep + os.defpath,
           "LEAN_PATH": os.pathsep.join([str(out), *libs]),
           "LEAN_NUM_THREADS": "2", "LANG": "en_US.UTF-8", "HOME": str(Path.home())}
    version = subprocess.check_output([str(bins / "lean"), "--version"], cwd=work, env=env,
                                      text=True, timeout=45).strip()
    require("version 4.33.1," in version and LOCK["lean_commit"] in version and "Release" in version,
            "Unexpected Lean version " + version)
    print(version, flush=True)
    if args.prepare:
        print("Input check only")
        return

    steps, axioms = [], {}
    flags = ["-j2", "-t0", "-DwarningAsError=true", "-R", "."]
    receipt = dict(started_utc=started, version=version, tool_sha256=tools, lock_sha256=lock,
                   verifier_sha256=driver, dependency_archive_sha256=archive,
                   package_commits=LOCK["packages"], clean_output=True, flags=flags,
                   modules=order, steps=steps, axioms=axioms)

    def run(cmd, module, kind, timeout):
        print(f"{kind} {module}", flush=True)
        start = time.monotonic()
        proc = subprocess.run([str(bins / cmd[0]), *cmd[1:]], env=env, cwd=work, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout)
        elapsed = round(time.monotonic() - start, 3)
        output = proc.stdout.strip()
        if output:
            print(output, flush=True)
        require(proc.returncode == 0, f"{kind} failed for {module} with {proc.returncode}")
        steps.append(dict(module=module, stage=kind, seconds=elapsed, exit_code=proc.returncode,
                          output=output))
        if kind == "compile":
            for line in output.splitlines():
                match = AXIOM.fullmatch(line)
                require(match, f"Unexpected compiler output from {module}")
                name, values = match.groups()
                used = {v.strip() for v in values.split(",") if v.strip()}
                require(used <= ALLOWED and name not in axioms, f"Axiom audit failed for {name}")
                axioms[name] = sorted(used)
        else:
            expected = "replaying " + module + (" with --fresh" if kind == "fresh" else "")
            require(output == expected, f"Unexpected replay output from {module}")
        print(f"OK {elapsed:.3f}s", flush=True)

    for mod in order:
        path = mod.replace(".", "/")
        obj = "objects/" + path + ".olean"
        run(["lean", *flags, "-o", obj, path + ".lean"], mod, "compile", 1800)
        require((work / obj).is_file(), f"No output for {mod}")
        steps[-1]["object_sha256"] = digest(work / obj)
    require(set(axioms) == queries and REQUIRED <= set(axioms), "Missing axiom report")
    for mod in order:
        run(["leanchecker", "-v", mod], mod, "replay", 1800)
    run(["leanchecker", "-v", "--fresh", "Lazebnik"], "Lazebnik", "fresh", 21600)
    require(source_digests() == LOCK["project"] and inspect_sources(work) == (order, queries),
            "Sources changed during build")
    require(tools == tool_hashes(tc) and packages(args.packages.resolve()) == libs and
            lock == digest(ROOT / "lock.json") and driver == digest(Path(__file__)),
            "Inputs changed during build")
    receipt.update(completed_utc=utc(), status="PASS")
    with args.receipt.open("x", encoding="utf-8") as file:
        json.dump(receipt, file, indent=2, sort_keys=True)
        file.write("\n")
    print(f"PASS. {len(steps)} compiler and replay checks.", flush=True)


if __name__ == "__main__":
    main()

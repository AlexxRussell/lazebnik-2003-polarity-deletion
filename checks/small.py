"""Exact independent SAT controls. No proof step in the manuscript uses these."""
from itertools import combinations
from pathlib import Path
from subprocess import run
import sys

def formula(q, delta, dest):
    n = q * (q+1)
    goal = n * (q+1) // 2 - q + delta
    edges = {e: i+1 for i,e in enumerate(combinations(range(n),2))}
    def E(x,y):
        return edges[tuple(sorted((x,y)))]
    nextvar = len(edges)
    def var():
        nonlocal nextvar
        nextvar += 1
        return nextvar
    clauses = []
    def add(*args):
        clauses.append(args)
    # A monotone threshold network. Returned entry k asserts at least k inputs.
    T = var()
    add(T)
    def count(xs, top):
        current = [T] + [-T] * top
        for x in xs:
            new = [T]
            for k in range(1,top+1):
                z=var()
                a,b=current[k],current[k-1]
                # z <-> a OR (b AND x)
                add(-a,z)
                add(-b,-x,z)
                add(-z,a,b)
                add(-z,a,x)
                new.append(z)
            current = new
        return current
    for a,b,c,d in combinations(range(n),4):
        for u,v,w in [(b,c,d),(b,d,c),(c,b,d)]:
            add(-E(a,u),-E(u,v),-E(v,w),-E(w,a))
    # Pick 0 of maximum degree. Order its neighbours first, pairing off
    # the edges of their induced matching. Each remaining point sees at
    # most one neighbour of 0. Sort these points by that index, null last.
    for x in range(2,n):
        add(-E(0,x),E(0,x-1))
    for x in range(1,n):
        deg = count([E(x,y) for y in range(n) if x!=y], n-1)
        for k in range(1,n):
            add(-deg[k],E(0,k))
    for i,j in combinations(range(1,n),2):
        if j!=i+1 or not i%2:
            add(-E(0,j),-E(i,j))
        elif i>1:
            add(-E(0,j),-E(i,j),E(i-2,j-2))
    for u in range(2,n-1):
        for j in range(1,u):
            add(E(0,u),-E(0,j),-E(u+1,j),*[E(u,i) for i in range(1,j+1)])
    add(count(list(edges.values()),goal)[goal])
    dest.write_text(f'p cnf {nextvar} {len(clauses)}\n' +
                    ''.join(' '.join(map(str,c))+' 0\n' for c in clauses))
    return goal

if __name__ == '__main__':
    root = Path(__file__).resolve().parent
    for q in [2,3]:
        for d in [0,1]:
            path=root/f'q{q}_plus{d}.cnf'
            goal=formula(q,d,path)
            expect='UNSAT' if d else 'SAT'
            cmd = ['o47', 'weapon', 'sat', path.name]
            if d:
                cmd.append(path.with_suffix('.drat').name)
            res=run([*cmd, 'expect='+expect], text=True, cwd=root,
                    capture_output=True,timeout=150)
            (root/(path.stem+'.txt')).write_text(res.stdout+res.stderr)
            print(q,goal,expect, res.returncode, res.stdout[:150],res.stderr[:130],flush=True)
            if res.returncode:
                sys.exit(1)

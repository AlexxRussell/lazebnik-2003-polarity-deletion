module

public import PolarDeletion.Parity

@[expose] public section

/-! Partition the signed deficit by sign. -/
namespace Deletion.Frame
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Frame V)

def P : Finset V := univ.filter fun i => 0 < G.s i
def Z : Finset V := univ.filter fun i => G.s i = 0
def U : Finset V := univ.filter fun i => G.s i < 0
def W : Finset V := univ \ G.P
def X (x : V) := G.N x ∩ G.Z
def Y (x : V) := G.N x ∩ G.P
def R (x : V) := G.M x ∩ G.Z
def n (x : V) := num (G.Y x)
def r (x : V) := num (G.R x)
def u (i : V) : ℤ := G.s i - 1
def b (i : V) : ℤ := G.u i + G.n i
def a (i : V) : ℤ := ∑ j ∈ G.Y i, G.s j
def α : ℤ := ∑ i ∈ G.P, G.u i

@[simp] theorem low {i : V} : i ∈ G.P ↔ 0 < G.s i := by simp [P]
@[simp] theorem full {i : V} : i ∈ G.Z ↔ G.s i = 0 := by simp [Z]
@[simp] theorem high {i : V} : i ∈ G.U ↔ G.s i = -1 := by
  have := G.lower i
  simp only [U, mem_filter, mem_univ, true_and]; omega
@[simp] theorem nonlow {i : V} : i ∈ G.W ↔ G.s i ≤ 0 := by simp [W]
@[simp] theorem inX {x i : V} : i ∈ G.X x ↔ i ∈ G.N x ∧ i ∈ G.Z := mem_inter
@[simp] theorem inY {x i : V} : i ∈ G.Y x ↔ i ∈ G.N x ∧ i ∈ G.P := mem_inter
@[simp] theorem inR {x i : V} : i ∈ G.R x ↔ i ∈ G.M x ∧ i ∈ G.Z := mem_inter

theorem lo1 {i : V} (hi : i ∈ G.P) : 1 ≤ G.s i := G.low.mp hi
theorem un {i : V} (hi : i ∈ G.P) : 0 ≤ G.u i := by
  have := G.lo1 hi; unfold u; omega
theorem nn_n (x : V) : 0 ≤ G.n x := nn _
theorem nn_b {i : V} (hi : i ∈ G.P) : 0 ≤ G.b i := add_nonneg (G.un hi) (G.nn_n i)
theorem nn_a (x : V) : 0 ≤ G.a x :=
  sum_nonneg fun _ hy => (G.low.mp (G.inY.mp hy).2).le
theorem na (x : V) : G.n x ≤ G.a x := by
  unfold a n
  rw [← nsum]
  exact sum_le_sum fun _ hi => G.lo1 (G.inY.mp hi).2
theorem sum_a (x : V) : G.a x = G.n x + ∑ j ∈ G.Y x, G.u j := by
  simp only [a,n,u,sum_sub_distrib,nsum]; omega
theorem nz {i : V} (hi : i ∈ G.P) : i ∉ G.Z := by
  intro hn
  have := G.lo1 hi
  rw [G.full.mp hn] at this; omega
theorem notlow {i : V} (hi : i ∈ G.Z) : i ∉ G.P := fun h => G.nz h hi
theorem ZW : G.Z ⊆ G.W := fun _ h => G.nonlow.mpr (G.full.mp h).le
theorem UW : G.U ⊆ G.W := by
  intro i hi
  rw [G.nonlow, G.high.mp hi]; omega

theorem splitW (f : V → ℤ) : ∑ i ∈ G.W, f i = (∑ i ∈ G.Z, f i) + ∑ i ∈ G.U, f i := by
  have heq : G.W \ G.Z = G.U := by
    ext i
    have := G.lower i
    simp only [mem_sdiff, G.nonlow, G.full, G.high]; omega
  rw [← wtPart G.ZW f, heq]

theorem splitP (f : V → ℤ) : ∑ i, f i = (∑ i ∈ G.P, f i) + ∑ i ∈ G.W, f i :=
  (wtPart (subset_univ G.P) f).symm

theorem cardW : num G.W = num G.Z + num G.U := by
  simpa only [nsum] using G.splitW (fun _ => 1)

theorem cardP : num G.P + num G.W = G.q*(G.q+1) := (numPart (subset_univ G.P)).trans G.size

theorem sumZ : ∑ i ∈ G.Z, G.s i = 0 := sum_eq_zero (fun _ hi => G.full.mp hi)
theorem sumU : ∑ i ∈ G.U, G.s i = -num G.U := by
  rw [sum_congr (s₁ := G.U) (f := G.s) (g := fun _ => (-1:ℤ)) rfl
    (fun _ hi => G.high.mp hi),nconst]
  ring
theorem sumP : ∑ i ∈ G.P, G.s i = 2*G.q-2+num G.U := by
  have h := G.total
  rw [G.splitP,G.splitW,G.sumZ,G.sumU] at h
  omega
theorem capP : num G.P ≤ 2*G.q-2+num G.U := by
  rw [← G.sumP, ← nsum]
  exact sum_le_sum fun _ hi => G.lo1 hi

theorem card_degZ {x : V} (h : x ∈ G.Z) : num (G.N x) = G.q+1 := by
  rw [G.degree,G.full.mp h,sub_zero]
theorem card_degU {x : V} (h : x ∈ G.U) : num (G.N x) = G.q+2 := by
  rw [G.degree,G.high.mp h]; ring
theorem card_degP {x : V} (h : x ∈ G.P) : num (G.N x) ≤ G.q := by
  have := G.lo1 h; rw [G.degree]; omega
theorem asu_signed (x : V) : G.asu x = G.a x - num (G.N x ∩ G.U) := by
  have heq : (∑ j ∈ G.N x, G.s j) = ∑ j, bit (G.N x) j * G.s j := by
    rw [bit_weight, univ_inter]
  unfold asu
  rw [heq, G.splitP, G.splitW, bit_weight, bit_weight, bit_weight,
    inter_comm G.P,inter_comm G.Z,inter_comm G.U]
  have hz : (∑ j ∈ G.N x ∩ G.Z, G.s j) = 0 :=
    sum_eq_zero (fun _ hj => G.full.mp (mem_inter.mp hj).2)
  have hu : (∑ j ∈ G.N x ∩ G.U, G.s j) = -num (G.N x ∩ G.U) := by
    rw [sum_congr (s₁ := G.N x ∩ G.U) (f := G.s) (g := fun _ => (-1:ℤ)) rfl
      (fun _ hj => G.high.mp (mem_inter.mp hj).2),nconst]
    ring
  rw [hz,hu,zero_add]
  rfl

end Deletion.Frame

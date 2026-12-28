module

public import PolarDeletion.Cap

@[expose] public section

/-! Consequences of the maximum-degree bound and full-vertex transport. -/
namespace Deletion.Frame
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Frame V)

theorem collapse : G.U = ∅ := empty_of_zero G.high_zero
theorem WZ : G.W = G.Z := by
  ext i; have := G.cap i
  rw [G.nonlow, G.full]; omega
theorem PZ : num G.P + num G.Z = G.q*(G.q+1) := by simpa only [G.WZ] using G.cardP
theorem sP : ∑ i ∈ G.P, G.s i = 2*G.q-2 := by rw [G.sumP,G.high_zero,add_zero]
theorem uP : G.α = 2*G.q-2-num G.P := by
  simp only [α,u,sum_sub_distrib,G.sP,nsum]
theorem nP : num G.P = 2*G.q-2-G.α := by rw [G.uP]; omega
theorem nZ : num G.Z = G.q^2-G.q+2+G.α := by linarith only [G.PZ,G.nP]
theorem part (D : Finset V) : num (D ∩ G.P)+num (D ∩ G.Z) = num D := by
  rw [← G.WZ, show D ∩ G.W = D \ G.P by ext; simp only [W,mem_sdiff,mem_inter,mem_univ]; tauto,
    part_num]
theorem split_sum (D : Finset V) (f : V → ℤ) :
    (∑ i ∈ D ∩ G.P, f i)+(∑ i ∈ D ∩ G.Z, f i) = ∑ i ∈ D, f i := by
  rw [← G.WZ, show D ∩ G.W = D \ G.P by ext; simp only [W,mem_sdiff,mem_inter,mem_univ]; tauto,
    part_sum]

theorem t_formula (x : V) : G.t x = G.q*G.s x + G.a x - 1 := by
  rw [G.row,G.asu_signed,G.collapse,inter_empty,num_empty, sub_zero]
theorem tZ {x : V} (hx : x ∈ G.Z) : G.t x = G.a x-1 := by
  rw [G.t_formula,G.full.mp hx,mul_zero,zero_add]
theorem asu_eq (x : V) : G.asu x = G.a x := by rw [G.asu_signed,G.collapse,inter_empty,num_empty,sub_zero]
theorem full_sees {x : V} (hx : x ∈ G.Z) : 1 ≤ G.n x := by
  by_contra! hn
  have h0 : G.Y x = ∅ := empty_of_zero (show G.n x = 0 by have := G.nn_n x; omega)
  have h := G.tnn x
  rw [G.tZ hx, a,h0,sum_empty] at h
  omega

theorem sizeX (x : V) : num (G.X x) = G.q-G.b x := by
  have h := G.part (G.N x)
  rw [G.degree] at h
  unfold X b u n Y
  omega

theorem xcap (x : V) : num (G.X x) ≤ G.q := by
  rw [G.sizeX]
  by_cases h : x ∈ G.Z
  · have hn := G.full_sees h
    unfold b u; rw [G.full.mp h]; omega
  · have hp : x ∈ G.P := G.low.mpr (by have := G.cap x; rw [G.full] at h; omega)
    have := G.nn_b hp; omega

theorem ff {x y : V} (hx : x ∈ G.Z) (hy : y ∈ G.Z) :
    num (G.N y ∩ G.M x) = num (G.N x ∩ G.M y) := by
  have h := G.flow y x
  simpa only [G.full.mp hx, G.full.mp hy, mul_zero,add_zero,sub_zero] using h

theorem fl {x : V} (hx : x ∈ G.Z) (i : V) :
    (∑ v ∈ G.N x, G.B i v) = G.s i + num (G.N i ∩ G.M x) := by
  rw [G.commute,G.Bsum,G.full.mp hx,mul_zero,add_zero,sub_zero,inter_comm (G.M x),add_comm]

theorem cover {x i z : V} (hx : x ∈ G.Z) (hi : i ∈ G.Y x) (hz : z ∈ G.R i) :
    ∃ j ∈ G.M x, z ∈ G.N j := by
  have hn : 1 ≤ num (G.N x ∩ G.M z) :=
    one_le_inter (G.inY.mp hi).1 (G.rev (G.inR.mp hz).1)
  rw [← G.ff hx (G.inR.mp hz).2] at hn
  obtain ⟨j,hj⟩ := nonemp (D := G.N z ∩ G.M x) (by omega)
  exact ⟨j,(mem_inter.mp hj).2,G.sym (mem_inter.mp hj).1⟩

theorem r_le {x i : V} (hx : x ∈ G.Z) (hi : i ∈ G.Y x) :
    G.r i ≤ ∑ j ∈ G.M x, num (G.X j) := by
  apply cover_le
  intro z hz
  obtain ⟨j,hj,h⟩ := G.cover hx hi hz
  exact ⟨j,hj,G.inX.mpr ⟨h,(G.inR.mp hz).2⟩⟩

theorem asu_low {z i : V} (hi : i ∈ G.Y z) : G.s i ≤ G.a z := by
  have ht := total_ge (singleton_subset_iff.mpr hi) G.s (fun v _ => G.cap v)
  rw [sum_singleton] at ht
  exact ht

theorem tF {i z : V} (hi : i ∈ G.P) (hz : z ∈ G.X i) : G.u i ≤ G.t z := by
  obtain ⟨h1,h2⟩ := G.inX.mp hz
  have ht := G.asu_low (G.inY.mpr ⟨G.sym h1,hi⟩)
  rw [G.tZ h2]; unfold u; omega

theorem Xminus {i z : V} (hi : i ∈ G.P) (hz : z ∈ G.X i) :
    G.t z - G.u i = ∑ k ∈ (G.Y z).erase i, G.s k := by
  obtain ⟨h1,h2⟩ := G.inX.mp hz
  have hm : i ∈ G.Y z := G.inY.mpr ⟨G.sym h1,hi⟩
  rw [G.tZ h2, a, ← sum_erase_add _ _ hm, u]
  omega

theorem splitB {x : V} (hx : x ∈ G.Z) {i : V} (hi : i ∈ G.P) :
    (∑ v ∈ G.Y x, G.B i v)+num (G.N x ∩ G.R i) = G.s i + num (G.N i ∩ G.M x) := by
  rw [← G.fl hx, ← G.split_sum (G.N x) (G.B i)]
  unfold Y R
  congr 1
  have he : G.N x ∩ (G.M i ∩ G.Z) = (G.N x ∩ G.Z) ∩ G.M i := by
    ext; simp only [mem_inter]; tauto
  rw [he, ← bit_sum]
  refine sum_congr rfl fun z hz => ?_
  have hn : i ≠ z := by rintro rfl; exact G.nz hi (mem_inter.mp hz).2
  rw [G.Boff hn]

end Deletion.Frame

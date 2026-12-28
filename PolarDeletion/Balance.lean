module

public import PolarDeletion.Heavy

@[expose] public section

namespace Deletion.Frame
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Frame V)

def D (x : V) : ℤ := max (G.n x - 2) 0
def pr (x : V) : ℤ := 2-G.n x + G.D x
noncomputable def jall := G.C.biUnion G.J
noncomputable def yall := G.C.biUnion G.Y

theorem sum_b (I : Finset V) :
    ∑ i ∈ I, G.b i = (∑ i ∈ I, G.u i) + G.L I := by
  simp only [b,sum_add_distrib,L]

theorem sum_D (f : V → ℤ) :
    (∑ i ∈ G.C, ∑ z ∈ G.X i, f z)+(∑ z ∈ G.Z0, f z)=∑ z ∈ G.Z, f z := by
  rw [bi_sum G.Xdisj]
  apply wtPart
  intro z hz
  obtain ⟨_,_,hv⟩ := mem_biUnion.mp hz
  exact (G.inX.mp hv).2

theorem sum_n : (∑ x ∈ G.Z, G.n x) = num G.P*G.q-G.α-G.L G.P := by
  unfold n Y
  rw [G.swap_num]
  change (∑ i ∈ G.P, num (G.X i)) = _
  simp only [G.sizeX, sum_sub_distrib,nconst,G.sum_b,α]
  ring

theorem pr_all : (∑ x ∈ G.Z, G.pr x) =
    4 + (G.q+3)*G.α + G.L G.P + ∑ z ∈ G.Z, G.D z := by
  simp only [pr, sum_add_distrib,sum_sub_distrib,nconst,G.sum_n,G.nZ,G.nP]
  ring

theorem pr_zero {x : V} (hx : x ∈ G.Z0) : G.pr x = 0 := by
  have := G.Z0n hx
  unfold pr D; omega

theorem pr_count :
    (∑ i ∈ G.C, ∑ z ∈ G.X i, G.pr z) =
    4 + (G.q+3)*G.α + G.L G.P + ∑ z ∈ G.Z, G.D z := by
  have hh := G.sum_D G.pr
  have he : ∑ z ∈ G.Z0, G.pr z = 0 := sum_eq_zero fun _ h => G.pr_zero h
  rw [he,add_zero,G.pr_all] at hh
  exact hh

theorem small_alpha : G.α < num G.C := by
  have hp : ∀ i ∈ G.C, (∑ z ∈ G.X i, G.pr z) ≤ G.q := by
    intro i _
    apply le_trans _ (G.xcap i)
    rw [← nsum (G.X i)]
    apply sum_le_sum
    intro z hz
    have hh := G.full_sees (G.inX.mp hz).2
    unfold pr D; omega
  have he := le_const_sum hp
  rw [G.pr_count] at he
  have hn : 0 ≤ G.α := sum_nonneg fun _ hi => G.un hi
  have hl : 0 ≤ G.L G.P := sum_nonneg fun i _ => G.nn_n i
  have hs : 0 ≤ ∑ z ∈ G.Z, G.D z := sum_nonneg fun _ _ => le_max_right _ _
  by_contra! hb
  linarith only [he,hn,hl,hs,mul_le_mul_of_nonneg_right hb (show 0 ≤ G.q by have := G.two; omega)]

theorem small_AO : G.AO < num G.T := by
  linarith only [G.small_alpha,G.Fnum,G.UCadd,G.TF_num]

theorem LT : num G.T ≤ G.L G.T := by
  unfold L; rw [← nsum]
  exact sum_le_sum fun _ hi => G.Tdegree hi

theorem Hbound (hsmall : num G.C < G.q) :
    num G.H ≤ G.AO*(G.h+1) + G.L G.T-num G.T + G.α := by
  have hn := G.small_AO
  have ht : 0 < num G.T := G.AOnn.trans_lt hn
  have ha : 0 ≤ G.α := sum_nonneg fun _ hi => G.un hi
  have h1 := mul_le_mul_of_nonneg_right hn.le
    (show 0 ≤ G.L G.T-num G.T+G.α by have := G.LT; omega)
  apply le_of_mul_le_mul_left _ ht
  linarith only [G.charge hsmall,h1]

theorem yall_size : num G.yall = G.L G.C := (bi_num G.Ydisj).symm

theorem disjoint_JY : Disjoint G.jall G.yall := by
  apply disjoint_left.mpr
  intro j hj hy
  obtain ⟨i,hi,h1⟩ := mem_biUnion.mp hj
  obtain ⟨k,hk,h2⟩ := mem_biUnion.mp hy
  exact G.JY hi hk h1 (G.inY.mp h2).1

theorem JY_bound : (∑ i ∈ G.C, ∑ k ∈ G.Y i, (G.b k-1)) +
    (∑ i ∈ G.C, ∑ j ∈ G.J i, G.b j) ≤ G.α + G.L G.P - G.L G.C := by
  rw [bi_sum G.Ydisj,bi_sum G.Jdisj,sum_sub_distrib,nsum]
  have hsub : G.jall ∪ G.yall ⊆ G.P := by
    intro j hj
    rcases mem_union.mp hj with h|h
    · obtain ⟨i,hi,h1⟩ := mem_biUnion.mp h
      exact G.JP hi h1
    · obtain ⟨i,_,h1⟩ := mem_biUnion.mp h
      exact (G.inY.mp h1).2
  have hh := total_ge hsub G.b (fun _ hi => G.nn_b hi)
  rw [sum_union G.disjoint_JY,G.sum_b G.P] at hh
  change (∑ k ∈ G.yall, G.b k)-num G.yall+(∑ j ∈ G.jall, G.b j) ≤ _
  unfold α
  linarith only [hh,G.yall_size]

theorem pr_low {i : V} (hi : i ∈ G.C) :
    (∑ z ∈ G.X i, G.pr z) = 2+G.α-G.u i+(∑ j ∈ G.Y i, (G.b j-1))
      +(∑ z ∈ G.X i, G.D z)+(∑ j ∈ G.J i, G.b j)+G.E i := by
  have hh := G.raw (G.CP hi)
  rw [G.nP,sum_sub_distrib,nsum,G.sizeX] at hh
  simp only [pr, sum_add_distrib, sum_sub_distrib, nconst, G.sizeX,E]
  unfold b u at hh ⊢
  unfold n at hh ⊢
  linarith only [hh]

theorem D0_bound :
    (∑ z ∈ G.Z0, G.D z) ≤
      2*num G.C-4-(G.h+2)*G.α-G.UC-G.L G.C+G.excessTotal := by
  have he := sum_congr (s₁ := G.C) rfl fun i hi => G.pr_low hi
  rw [G.pr_count] at he
  simp only [sum_add_distrib, sum_sub_distrib, nconst,mul_one] at he
  have hh := G.JY_bound
  simp only [sum_sub_distrib,nsum] at hh
  unfold h UC excessTotal
  linarith only [he,hh,G.sum_D G.D]

theorem Z0_count :
    num G.Z0 = G.q*(G.h-1)+2+G.α+G.UC+G.L G.C := by
  have he := G.sum_D (fun _ => 1)
  simp only [nsum,G.sizeX,sum_sub_distrib,nconst,G.nZ,G.sum_b] at he
  unfold h UC
  linarith only [he]

theorem D0_lower :
    num G.Z0 - num G.H ≤ ∑ z ∈ G.Z0, G.D z := by
  have hh : G.H ⊆ G.Z0 := filter_subset _ _
  rw [← inter_eq_right.mpr hh,← bit_sum, ← nsum G.Z0,← sum_sub_distrib]
  apply sum_le_sum
  intro z hz
  have hn := G.Z0n hz
  by_cases h : G.n z=2
  · rw [b1 (show z ∈ G.H from mem_filter.mpr ⟨hz,h⟩)]
    unfold D; omega
  · unfold D
    have := bit_bounds G.H z
    omega

end Deletion.Frame

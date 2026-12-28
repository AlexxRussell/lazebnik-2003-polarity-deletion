module

public import PolarDeletion.Limit

@[expose] public section

namespace Deletion.Frame
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Frame V)

def good : Finset V := G.Z.filter fun x => G.t x = 0
def eU : ℤ := ∑ y ∈ G.U, G.n y
def internal : ℤ := ∑ y ∈ G.U, num (G.N y ∩ G.W)
def parity (q : ℤ) : ℤ := if Even q then 0 else 1

theorem par_range (q : ℤ) : parity q = 0 ∨ parity q = 1 := by
  unfold parity; split <;> simp

@[simp] theorem good_iff {x : V} : x ∈ G.good ↔ x ∈ G.Z ∧ G.t x = 0 := mem_filter

theorem high_lower {y : V} (hy : y ∈ G.U) : parity G.q ≤ G.t y := by
  unfold parity
  split
  · exact G.tnn _
  · rename_i h
    apply G.odd_pos
    rw [G.card_degU hy]
    intro he
    obtain ⟨r,hr⟩ := he
    exact h ⟨r-1,by omega⟩

theorem no_good_even (h : Even G.q) : num G.good = 0 := by
  have he : G.good = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨h1,h2⟩ := G.good_iff.mp hx
    have ho : ¬ Even (num (G.N x)) := by
      rw [G.card_degZ h1]
      rintro ⟨r,hr⟩
      obtain ⟨k,hk⟩ := h
      omega
    have := G.odd_pos x ho
    omega
  rw [he,num_empty]

theorem high_adj_good {y x : V} (hy : y ∈ G.U) (hx : x ∈ G.good) : x ∈ G.N y := by
  obtain ⟨hz,ht⟩ := G.good_iff.mp hx
  have hm : G.M x = ∅ := empty_of_zero ht
  have hflow := G.flow y x
  rw [G.full.mp hz,G.high.mp hy,hm,inter_empty,num_empty] at hflow
  have := nn (G.N x ∩ G.M y)
  have := bit_bounds (G.N x) y
  apply G.sym
  apply mem1
  omega

theorem cutoff_good (hu : 2 ≤ num G.U) : num G.good ≤ 1 := by
  obtain ⟨y,hy,z,hz,hn⟩ := pair_of_two hu
  exact (nle (show G.good ⊆ G.N y ∩ G.N z from fun _ hx =>
    mem_inter.mpr ⟨G.high_adj_good hy hx,G.high_adj_good hz hx⟩)).trans (G.thin hn)

theorem good_le_internal (hu : 1 ≤ num G.U) : num G.good ≤ G.internal := by
  obtain ⟨y,hy⟩ := nonemp (D := G.U) (by omega)
  have hh : G.good ⊆ G.N y ∩ G.W := fun _ hx =>
    mem_inter.mpr ⟨G.high_adj_good hy hx, G.ZW (G.good_iff.mp hx).1⟩
  have hs := total_ge (singleton_subset_iff.mpr hy)
    (fun z => num (G.N z ∩ G.W)) (fun _ _ => nn _)
  rw [sum_singleton] at hs
  exact (nle hh).trans hs

theorem demand_cap :
    (∑ v ∈ G.W, G.a v) ≤ G.q*(2*G.q-2+num G.U) := by
  unfold a Y
  rw [G.swap_wt,← G.sumP, mul_sum]
  apply sum_le_sum
  intro v hv
  exact mul_le_mul_of_nonneg_right ((nle inter_subset_left).trans (G.card_degP hv))
    (G.low.mp hv).le

theorem demand :
    G.internal ≤ (3-parity G.q)*num G.U - 4 + num G.good := by
  have hU : num G.U*(G.q+1+parity G.q) + (∑ y ∈ G.U, num (G.N y ∩ G.U)) ≤
      ∑ y ∈ G.U, G.a y := by
    rw [← nconst, ← sum_add_distrib]
    refine sum_le_sum fun y hy => ?_
    have he := G.row y
    rw [G.high.mp hy,G.asu_signed] at he
    linarith only [he,G.high_lower hy]
  have hZ : 2*num G.Z-num G.good+(∑ x ∈ G.Z, num (G.N x ∩ G.U)) ≤
      ∑ x ∈ G.Z, G.a x := by
    have hsub : G.good ⊆ G.Z := fun _ hx => (G.good_iff.mp hx).1
    rw [← inter_eq_right.mpr hsub,← bit_sum, mul_comm 2, ← nconst, ← sum_sub_distrib,
      ← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    have he := G.row x
    rw [G.full.mp hx,G.asu_signed] at he
    by_cases hm : x ∈ G.good
    · rw [b1 hm]; linarith only [he,G.tnn x]
    · rw [b0 hm]
      have hn : G.t x ≠ 0 := fun h => hm (G.good_iff.mpr ⟨hx,h⟩)
      have ht : 1 ≤ G.t x := by have := G.tnn x; omega
      linarith only [he,ht]
  have hw : G.internal = (∑ y ∈ G.U, num (G.N y ∩ G.Z)) +
      ∑ y ∈ G.U, num (G.N y ∩ G.U) := by
    unfold internal
    rw [G.swap_num,G.splitW, G.swap_num G.Z G.U]
  have h := G.demand_cap
  rw [G.splitW] at h
  rw [G.swap_num] at hZ
  linarith only [h,hU,hZ,hw,G.capP,G.cardP,G.cardW]

theorem eU_add : G.eU + G.internal = num G.U*(G.q+2) := by
  unfold eU internal n Y
  rw [← sum_add_distrib,← nconst]
  apply sum_congr rfl
  intro y hy
  have he : G.N y ∩ G.W = G.N y \ G.P := by ext; simp only [W,mem_sdiff,mem_inter,mem_univ]; tauto
  rw [he,part_num,G.card_degU hy]

theorem eU_cap : 2*G.eU ≤ 2*num G.P + num G.U * (num G.U-1) := by
  have he : G.eU = ∑ x ∈ G.P, num (G.N x ∩ G.U) := G.swap_num _ _
  rw [he]
  have hh := G.pairs G.P G.U
  have hl : (∑ x ∈ G.P, (2*num (G.N x ∩ G.U)-2)) ≤ _ :=
    (show (∑ x ∈ G.P, (2*num (G.N x ∩ G.U)-2)) ≤
        ∑ x ∈ G.P, num (G.N x ∩ G.U)*(num (G.N x ∩ G.U)-1) from
      sum_le_sum fun x _ => by linarith only [int_tangent (num (G.N x ∩ G.U)) 2]).trans hh
  rw [sum_sub_distrib,← mul_sum,nconst] at hl
  linarith only [hl]

end Deletion.Frame

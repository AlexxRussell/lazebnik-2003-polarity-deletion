module

public import PolarDeletion.Frame

@[expose] public section

/-! Bounds for the incidence relation and a lemma on two covers. -/

namespace Deletion
open Finset
variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem total_ge {D E : Finset V} (h : D ⊆ E) (f : V → ℤ)
    (hf : ∀ i ∈ E, 0 ≤ f i) : ∑ i ∈ D, f i ≤ ∑ i ∈ E, f i :=
  sum_le_sum_of_subset_of_nonneg h (fun i hi _ => hf i hi)

theorem bi_sum {I : Finset V} {F : V → Finset V}
    (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ z ∈ F i, z ∉ F j)
    (g : V → ℤ) : (∑ i ∈ I, ∑ z ∈ F i, g z) = ∑ z ∈ I.biUnion F, g z := by
  symm
  apply sum_biUnion
  intro i hi j hj hn
  exact disjoint_left.mpr fun _ hz => h i hi j hj hn _ hz

theorem bi_num {I : Finset V} {F : V → Finset V}
    (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ z ∈ F i, z ∉ F j) :
    (∑ i ∈ I, num (F i)) = num (I.biUnion F) := by
  simpa only [nsum] using bi_sum h (fun _ => 1)

theorem cover_le {I T : Finset V} {F : V → Finset V} (h : ∀ z ∈ T, ∃ i ∈ I, z ∈ F i) :
    num T ≤ ∑ i ∈ I, num (F i) := by
  calc
    _ ≤ num (I.biUnion F) := nle fun z hz => mem_biUnion.mpr (h z hz)
    _ ≤ _ := by
      unfold num
      exact_mod_cast card_biUnion_le

theorem hit_sum {I D : Finset V} (F : V → Finset V) :
    (∑ x ∈ D, ∑ i ∈ I, bit (F i) x) = ∑ i ∈ I, num (F i ∩ D) := by
  rw [sum_comm]
  simp_rw [bit_sum, inter_comm D]

theorem disj_bound {I : Finset V} {F : V → Finset V} {E : Finset V}
    (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ z ∈ F i, z ∉ F j)
    (he : ∀ i ∈ I, F i ⊆ E) (g : V → ℤ) (hg : ∀ i ∈ E, 0 ≤ g i) :
    (∑ i ∈ I, ∑ z ∈ F i, g z) ≤ ∑ z ∈ E, g z := by
  rw [bi_sum h]
  apply total_ge _ _ hg
  intro z hz
  obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp hz
  exact he i hi hi'

theorem weight_pred (I : Finset V) (p : V → Prop) [DecidablePred p] (x : V) (hx : x ∈ I) :
    bit (I.filter p) x = if p x then 1 else 0 := by simp [bit, hx]

omit [DecidableEq V] in
theorem weight_num (I : Finset V) (p : V → Prop) [DecidablePred p] :
    (∑ x ∈ I, if p x then (1:ℤ) else 0) = num (I.filter p) := by
  rw [← sum_filter, nsum]

omit [DecidableEq V] in
theorem one_sub (T : Finset V) {x y : V} (h : x ≠ y) (hx : x ∈ T) (hy : y ∈ T) :
    2 ≤ num T := by
  have hw : 1 < T.card := one_lt_card.mpr ⟨x,hx,y,hy,h⟩
  unfold num; omega

theorem pcard {D : Finset V} {x y : V} (hx : x ∈ D) (hy : y ∈ D) (hne : x ≠ y)
    (h : num D = 2) : D = {x,y} := by
  symm
  apply eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
  simp [hne]
  unfold num at h
  omega

theorem twoTerms {D : Finset V} {x y : V} (hx : x ∈ D) (hy : y ∈ D) (hne : x ≠ y)
    (f : V → ℤ) (h : ∀ z ∈ D, 0 ≤ f z) : f x + f y ≤ ∑ z ∈ D, f z := by
  have hsub : ({x,y} : Finset V) ⊆ D := insert_subset hx (singleton_subset_iff.mpr hy)
  simpa [hne] using total_ge hsub f h

theorem wtPart {D E : Finset V} (h : D ⊆ E) (f : V → ℤ) :
    (∑ x ∈ D, f x) + (∑ x ∈ E \ D, f x) = ∑ x ∈ E, f x := by
  simpa only [inter_eq_right.mpr h] using part_sum E D f

theorem numPart {D E : Finset V} (h : D ⊆ E) : num D + num (E \ D) = num E := by
  simpa only [inter_eq_right.mpr h] using part_num E D

namespace Frame
variable [Fintype V] (G : Frame V)

theorem sum_hits (D I : Finset V) :
    (∑ x ∈ D, num (G.N x ∩ I)) = ∑ i ∈ I, num (G.N i ∩ D) := G.swap_num _ _

theorem count_cover {D I : Finset V} (h : ∀ z ∈ D, ∃ i ∈ I, z ∈ G.N i) :
    num D ≤ ∑ i ∈ I, num (G.N i ∩ D) := by
  rw [← G.swap_num, ← nsum D]
  apply sum_le_sum
  intro z hz
  obtain ⟨i,hi,hzi⟩ := h z hz
  exact one_le_inter (G.sym hzi) hi

theorem cover_bound {D I : Finset V} {x : V} (hD : D ⊆ G.N x)
    (hx : x ∉ I) (h : ∀ z ∈ D, ∃ i ∈ I, z ∈ G.N i) : num D ≤ num I := by
  apply (G.count_cover h).trans
  rw [← nsum I]
  refine sum_le_sum fun i hi => ?_
  exact (nle (inter_subset_inter (Subset.refl _) hD)).trans
    (G.thin (by rintro rfl; contradiction))

theorem cover_bound' {D I : Finset V} {x : V} (hD : D ⊆ G.N x)
    (hx : x ∉ I) (h : ∀ z ∈ D, 1 ≤ num (G.N z ∩ I)) : num D ≤ num I := by
  apply G.cover_bound hD hx
  intro z hz
  obtain ⟨i,hi⟩ := nonemp (show 0 < num (G.N z ∩ I) from by have := h z hz; omega)
  exact ⟨i,(mem_inter.mp hi).2,G.sym (mem_inter.mp hi).1⟩

theorem small_cover {D I : Finset V} {x : V}
    (hD : D ⊆ G.N x) (h : ∀ z ∈ D, 1 + bit I x ≤ num (G.N z ∩ I)) :
    num D ≤ num I := by
  apply le_trans (b := num (I.erase x)) _ (nle (erase_subset _ _))
  refine G.cover_bound' hD (notMem_erase _ _) ?_
  intro z hz
  have he : G.N z ∩ I.erase x = (G.N z ∩ I).erase x := by ext; simp; tauto
  rw [he]
  have heq := remove_one (G.N z ∩ I) x
  have hb : bit (G.N z ∩ I) x = bit I x := by simp [bit, G.sym (hD hz)]
  rw [hb] at heq
  have := h z hz
  omega

theorem two_covers {D I J : Finset V}
    (hI : ∀ z ∈ D, ∃ i ∈ I, z ∈ G.N i)
    (hJ : ∀ z ∈ D, ∃ j ∈ J, z ∈ G.N j)
    (hsize : ∀ i ∈ I, num (G.N i ∩ D) ≤ G.q) :
    num D ≤ G.q * num (I ∩ J) + num (I \ J) * num (J \ I) := by
  let C := (I ∩ J).biUnion G.N
  have hu : num (D ∩ C) ≤ G.q * num (I ∩ J) := by
    rw [mul_comm]
    refine (cover_le (F := fun i => G.N i ∩ D) (I := I ∩ J) ?_).trans
      (le_const_sum fun i hi => hsize i (mem_inter.mp hi).1)
    intro z hz
    obtain ⟨i,hi,hzi⟩ := mem_biUnion.mp (mem_inter.mp hz).2
    exact ⟨i,hi,mem_inter.mpr ⟨hzi,(mem_inter.mp hz).1⟩⟩
  have hd : num (D \ C) ≤ num (I \ J) * num (J \ I) := by
    refine (cover_le (F := fun i => G.N i ∩ (D \ C)) (I := I \ J) ?_).trans ?_
    · intro z hz
      obtain ⟨i,hi,hzi⟩ := hI z (mem_sdiff.mp hz).1
      have hij : i ∉ J :=
        fun h => (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨i, mem_inter.mpr ⟨hi,h⟩, hzi⟩)
      exact ⟨i,mem_sdiff.mpr ⟨hi,hij⟩,mem_inter.mpr ⟨hzi,hz⟩⟩
    · apply le_const_sum
      intro i hi
      refine G.cover_bound inter_subset_left (fun h => (mem_sdiff.mp h).2 (mem_sdiff.mp hi).1) ?_
      intro z hz
      obtain ⟨hzD,hzC⟩ := mem_sdiff.mp (mem_inter.mp hz).2
      obtain ⟨j,hj,hzj⟩ := hJ z hzD
      have hji : j ∉ I :=
        fun h => hzC (mem_biUnion.mpr ⟨j,mem_inter.mpr ⟨h,hj⟩,hzj⟩)
      exact ⟨j,mem_sdiff.mpr ⟨hj,hji⟩,hzj⟩
  rw [← part_num D C]
  exact add_le_add hu hd

end Frame
end Deletion

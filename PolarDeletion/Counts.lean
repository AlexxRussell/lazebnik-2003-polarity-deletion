module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Integer counts for finite families of neighbourhoods. -/

namespace Deletion
open Finset

variable {V : Type*}

def num (D : Finset V) : ℤ := D.card

variable [DecidableEq V]

def bit (D : Finset V) (x : V) : ℤ := if x ∈ D then 1 else 0

omit [DecidableEq V] in
theorem nn (D : Finset V) : 0 ≤ num D := by unfold num; omega

omit [DecidableEq V] in
@[simp] theorem num_empty : num (∅ : Finset V) = 0 := by simp [num]

omit [DecidableEq V] in
@[simp] theorem num_single (v : V) : num ({v} : Finset V) = 1 := by simp [num]

omit [DecidableEq V] in
theorem pos {D : Finset V} {x : V} (h : x ∈ D) : 1 ≤ num D := by
  have : 0 < D.card := card_pos.mpr ⟨x,h⟩
  unfold num
  omega

omit [DecidableEq V] in
theorem nonemp {D : Finset V} (h : 0 < num D) : D.Nonempty := by
  apply card_pos.mp
  unfold num at h
  omega

omit [DecidableEq V] in
theorem empty_of_zero {D : Finset V} (h : num D = 0) : D = ∅ := by
  simpa [num] using h

omit [DecidableEq V] in
theorem nle {D E : Finset V} (h : D ⊆ E) : num D ≤ num E := by
  unfold num
  exact_mod_cast card_le_card h

omit [DecidableEq V] in
theorem ncong {D E : Finset V} (h : ∀ x, x ∈ D ↔ x ∈ E) : num D = num E :=
  congrArg num (Finset.ext h)

omit [DecidableEq V] in
theorem nsum (D : Finset V) : (∑ _x ∈ D, (1 : ℤ)) = num D := by simp [num]

omit [DecidableEq V] in
theorem nconst (D : Finset V) (c : ℤ) : (∑ _x ∈ D, c) = num D * c := by simp [num]

theorem part_num (D E : Finset V) : num (D ∩ E) + num (D \ E) = num D := by
  have := card_sdiff_add_card_inter D E
  unfold num
  omega

theorem part_sum (D E : Finset V) (f : V → ℤ) :
    (∑ x ∈ D ∩ E, f x) + (∑ x ∈ D \ E, f x) = ∑ x ∈ D, f x := by
  exact sum_inter_add_sum_sdiff D E f

theorem disj_num {D E : Finset V} (h : Disjoint D E) : num (D ∪ E) = num D + num E := by
  simp [num, card_union_of_disjoint h]

theorem b1 {x : V} {D : Finset V} (h : x ∈ D) : bit D x = 1 := ite_eq_left h
theorem b0 {x : V} {D : Finset V} (h : x ∉ D) : bit D x = 0 := ite_eq_right h

theorem mem1 {x : V} {D : Finset V} (h : bit D x = 1) : x ∈ D := by
  by_contra hn
  rw [b0 hn] at h
  contradiction

theorem bit_bounds (D : Finset V) (x : V) : 0 ≤ bit D x ∧ bit D x ≤ 1 := by
  unfold bit
  split <;> omega

theorem bit_sum (D E : Finset V) : (∑ x ∈ D, bit E x) = num (D ∩ E) := by
  change (∑ x ∈ D, if x ∈ E then (1 : ℤ) else 0) = _
  rw [← sum_filter, nsum]
  exact ncong (by simp)

theorem bit_weight (D E : Finset V) (f : V → ℤ) :
    (∑ x ∈ D, bit E x * f x) = ∑ x ∈ D ∩ E, f x := by
  simp only [bit, ite_mul, one_mul, zero_mul, ← sum_filter]
  congr 1

theorem one_le_inter {D E : Finset V} {x : V} (hd : x ∈ D) (he : x ∈ E) :
    1 ≤ num (D ∩ E) := pos (mem_inter.mpr ⟨hd,he⟩)

omit [DecidableEq V] in
theorem sub_one {D : Finset V} (h : ∀ x ∈ D, ∀ y ∈ D, x = y) : num D ≤ 1 := by
  have hh : D.card ≤ 1 := card_le_one.mpr h
  unfold num
  omega

omit [DecidableEq V] in
theorem unique_of_num {D : Finset V} (h : num D ≤ 1) {x y : V}
    (hx : x ∈ D) (hy : y ∈ D) : x = y := by
  have h' : D.card ≤ 1 := by unfold num at h; omega
  exact card_le_one.mp h' _ hx _ hy

omit [DecidableEq V] in
theorem pair_of_two {D : Finset V} (h : 2 ≤ num D) :
    ∃ a ∈ D, ∃ b ∈ D, a ≠ b := by
  have hl : 1 < D.card := by unfold num at h; omega
  exact one_lt_card.mp hl

theorem remove_one (D : Finset V) (x : V) :
    num (D.erase x) + bit D x = num D := by
  by_cases h : x ∈ D
  · rw [b1 h]
    simp only [num, card_erase_of_mem h]
    have := card_pos.mpr (show D.Nonempty from ⟨x,h⟩)
    omega
  · rw [b0 h, erase_eq_of_notMem h, add_zero]

omit [DecidableEq V] in
theorem le_const_sum {D : Finset V} {f : V → ℤ} {a : ℤ} (h : ∀ x ∈ D, f x ≤ a) :
    (∑ x ∈ D, f x) ≤ num D * a := by
  rw [← nconst]; exact sum_le_sum h

omit [DecidableEq V] in
theorem const_le_sum {D : Finset V} {f : V → ℤ} {a : ℤ} (h : ∀ x ∈ D, a ≤ f x) :
    num D * a ≤ ∑ x ∈ D, f x := by
  rw [← nconst]; exact sum_le_sum h

theorem sum_lb {D : Finset V} {f : V → ℤ} {a : ℤ} (h : ∀ x ∈ D, a ≤ f x)
    {y : V} (hy : y ∈ D) :
    num D * a + (f y - a) ≤ ∑ x ∈ D, f x := by
  have hle := const_le_sum (D := D.erase y) (f := f) (a := a)
    (fun _ hx => h _ (mem_of_mem_erase hx))
  rw [← sum_erase_add _ _ hy]
  have hn := remove_one D y
  rw [b1 hy] at hn
  rw [← hn]
  linarith

omit [DecidableEq V] in
theorem nmul_eq (D E : Finset V) : num (D ×ˢ E) = num D * num E := by
  simp [num]

end Deletion

module

public import PolarDeletion.Incidence
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace Deletion
open Finset
variable {V : Type*} [DecidableEq V]

theorem int_tangent (x a : ℤ) : (a-1)*(2*x-a) ≤ x*(x-1) := by
  rcases le_or_gt a x with h|h
  · nlinarith [mul_nonneg (show 0 ≤ x-a by omega) (show 0 ≤ x-a+1 by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ a-x by omega) (show 0 ≤ a-x-1 by omega)]

theorem pair_nn (x : ℤ) : 0 ≤ x*(x-1) := by simpa using int_tangent x 1

omit [DecidableEq V] in
theorem squares (D : Finset V) (f : V → ℤ) :
    (∑ x ∈ D, f x)^2 ≤ num D * ∑ x ∈ D, (f x)^2 := by
  simpa [num] using sum_mul_sq_le_sq_mul_sq D (fun _ => (1 : ℤ)) f

namespace Frame
variable [Fintype V] (G : Frame V)

theorem pairs (D E : Finset V) :
    (∑ x ∈ D, num (G.N x ∩ E)*(num (G.N x ∩ E)-1)) ≤ num E * (num E-1) := by
  let f (x : V) := num (G.N x ∩ E)-1
  have hd : (∑ x ∈ D, num (G.N x ∩ E)*f x) = ∑ y ∈ E, ∑ x ∈ G.N y ∩ D, f x :=
    (G.swap_wt E D f).symm
  change (∑ x ∈ D, num (G.N x ∩ E)*f x) ≤ _
  rw [hd]
  apply le_const_sum
  intro y hy
  have he : (∑ x ∈ G.N y ∩ D, f x) = ∑ x ∈ G.N y ∩ D, num (G.N x ∩ E.erase y) := by
    refine sum_congr rfl fun x hx => ?_
    have h : y ∈ G.N x ∩ E := mem_inter.mpr ⟨G.sym (mem_inter.mp hx).1,hy⟩
    have hh := remove_one (G.N x ∩ E) y
    have her : G.N x ∩ E.erase y = (G.N x ∩ E).erase y := by ext; simp; tauto
    rw [b1 h] at hh
    rw [her]
    unfold f
    omega
  rw [he, G.swap_num]
  have hyc := remove_one E y
  rw [b1 hy] at hyc
  rw [show num E - 1 = num (E.erase y) by omega, ← nsum (E.erase y)]
  apply sum_le_sum
  intro z hz
  exact (nle (inter_subset_inter (Subset.refl _) inter_subset_left)).trans
    (G.thin (mem_erase.mp hz).1)

end Frame
end Deletion

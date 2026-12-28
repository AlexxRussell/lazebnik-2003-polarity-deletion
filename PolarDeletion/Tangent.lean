module

public import PolarDeletion.Pairs

@[expose] public section

namespace Deletion.Frame
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Frame V)

theorem degree_sum : ∑ x, num (G.N x) = G.q*(G.q+1)*(G.q+1) - (2*G.q-2) := by
  simp only [G.degree, sum_sub_distrib, nconst, G.size, G.total]

theorem tangent_vertex (y : V) :
    (G.q-1)*(2*(G.q*(G.q+1)*(G.q+1)-(2*G.q-2)-num (G.N y)-G.q*(G.q+1)+1)
    - G.q*(G.q*(G.q+1)-1)) ≤
    (G.q*(G.q+1)-num (G.N y))*(G.q*(G.q+1)-num (G.N y)-1) := by
  let D := (univ : Finset V).erase y
  let E := univ \ G.N y
  have he : num E = G.q*(G.q+1)-num (G.N y) := by
    have := numPart (subset_univ (G.N y))
    rw [G.size] at this
    unfold E; omega
  have hd : num D = G.q*(G.q+1)-1 := by
    have := remove_one univ y
    rw [b1 (mem_univ _), G.size] at this
    unfold D; omega
  have hsum : (∑ x ∈ D, num (G.N x)) + num (G.N y) =
      G.q*(G.q+1)*(G.q+1)-(2*G.q-2) := by
    rw [← G.degree_sum]
    exact sum_erase_add _ _ (mem_univ y)
  have hle := G.pairs D E
  rw [he] at hle
  have hh : (∑ x ∈ D, (G.q-1)*(2*(num (G.N x)-1)-G.q)) ≤
      ∑ x ∈ D, num (G.N x ∩ E)*(num (G.N x ∩ E)-1) := by
    refine sum_le_sum (fun x hx => le_trans ?_ (int_tangent _ G.q))
    have hnm := G.thin (mem_erase.mp hx).1
    have eq : G.N x ∩ E = G.N x \ G.N y := by ext; simp [E]
    rw [eq]
    have hn := part_num (G.N x) (G.N y)
    have := G.two
    apply mul_le_mul_of_nonneg_left <;> omega
  simp only [← mul_sum, sum_sub_distrib, nconst, hd] at hh
  have hx := hh.trans hle
  rw [show ∑ x ∈ D, num (G.N x) =
    G.q*(G.q+1)*(G.q+1)-(2*G.q-2)-num (G.N y) by omega] at hx
  linarith only [hx]

theorem lower (y : V) : -1 ≤ G.s y := by
  unfold s
  by_contra! h
  let b := num (G.N y)-G.q-3
  have hq := G.two
  have hn := G.size_le y
  have hb : 0 ≤ b := by unfold b; omega
  have hd : num (G.N y) = G.q+3+b := by unfold b; ring
  have hub : b ≤ G.q^2-4 := by nlinarith
  have hf : 0 ≤ b*(2*G.q^2-2*G.q-5-b) := by
    by_cases h2 : G.q = 2
    · rw [h2] at hub
      norm_num at hub
      rw [show b = 0 by omega, zero_mul]
    · apply mul_nonneg hb
      have h3 : 3 ≤ G.q := by omega
      nlinarith
  have ht := G.tangent_vertex y
  rw [hd] at ht
  nlinarith only [ht, hf, hq, sq_nonneg (G.q-2)]

end Deletion.Frame

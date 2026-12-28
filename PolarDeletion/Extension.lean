module

public import PolarDeletion.Balance

@[expose] public section

/-! Existence of the neighbourhood of the new vertex. -/
namespace Deletion.Frame
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Frame V)

theorem budget_C : G.budget G.C = G.UC + G.L G.C - num G.C := by
  rw [budget,sum_sub_distrib, nsum,G.sum_b]; rfl

theorem budget_T : G.budget G.T = G.L G.T - num G.T := by
  have hz : ∑ i ∈ G.T, G.u i = 0 := sum_eq_zero fun _ hi => (G.inT.mp hi).2
  rw [budget,sum_sub_distrib,nsum,G.sum_b,hz,zero_add]

theorem budget_F : G.budget G.F =
    G.UC + G.L G.C - num G.C - (G.L G.T-num G.T) := by
  have h : G.budget G.T + G.budget G.F = G.budget G.C :=
    G.TF_sum (fun i => G.b i-1)
  rw [G.budget_C,G.budget_T] at h
  omega

theorem pencil_size : G.q ≤ num G.C := by
  by_contra! hs
  have h1 : 1 ≤ G.h := by unfold h; omega
  have hL := G.D0_lower
  rw [G.Z0_count] at hL
  have hE := G.Ebound
  rw [G.budget_F] at hE
  have hH := G.Hbound hs
  have hU := G.D0_bound
  have hq : 0 ≤ G.q*(G.h-1) := mul_nonneg (by have := G.two; omega) (by omega)
  have hpos : 0 ≤ G.UC*(G.h-1) := mul_nonneg G.UCnn (by omega)
  rw [← G.UCadd] at hH hU hL
  linarith only [hL,hU,hE,hH,hq,hpos,G.LT]

/-- Choosing the added neighbours requires only the original graph. -/
theorem extension (q : ℕ) (hq : (q:ℤ) = G.q) :
    ∃ S : Finset V, S.card = q ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ x ∈ G.N i, x ∉ G.N j := by
  have hc : q ≤ G.C.card := by
    have h := G.pencil_size
    unfold num at h
    omega
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq hc
  exact ⟨S,hc,fun i hi j hj => G.pencil_disj i (hS hi) j (hS hj)⟩

end Deletion.Frame

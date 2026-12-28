module

public import PolarDeletion.Tangent

@[expose] public section

namespace Deletion.Frame
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Frame V)

theorem odd_miss (x : V) (ho : ¬ Even (num (G.N x))) :
    ∃ y ∈ G.N x, y ∈ G.M x := by
  classical
  by_contra! hn
  let H : SimpleGraph V := {
    Adj := fun i j => i ∈ G.N x ∧ j ∈ G.N x ∧ j ∈ G.N i
    symm := ⟨fun _ _ h => ⟨h.2.1,h.1,G.sym h.2.2⟩⟩
    loopless := ⟨fun i hi => G.loop i hi.2.2⟩ }
  have heq (i : V) : (H.degree i : ℤ) = bit (G.N x) i := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    change num (H.neighborFinset i) = _
    by_cases hi : i ∈ G.N x
    · rw [b1 hi]
      have hs : H.neighborFinset i = G.N x ∩ G.N i := by
        ext y
        rw [SimpleGraph.mem_neighborFinset, mem_inter]
        change (i ∈ G.N x ∧ y ∈ G.N x ∧ y ∈ G.N i) ↔ _
        exact and_iff_right hi
      rw [hs]
      have hne := (G.adj_ne hi).symm
      have ht := G.thin hne
      have hnh : num (G.N x ∩ G.N i) ≠ 0 :=
        fun h => hn i hi (G.miss.mpr ⟨hne, empty_of_zero h⟩)
      have := nn (G.N x ∩ G.N i)
      omega
    · rw [b0 hi]
      have hs : H.neighborFinset i = ∅ := by
        apply eq_empty_of_forall_notMem
        intro j hj
        rw [SimpleGraph.mem_neighborFinset] at hj
        exact hi hj.1
      rw [hs, num_empty]
  have hsum := sum_congr (s₁ := univ) rfl (fun i _ => heq i)
  rw [← Nat.cast_sum, H.sum_degrees_eq_twice_card_edges, bit_sum, univ_inter] at hsum
  apply ho
  refine ⟨(H.edgeFinset.card : ℤ), ?_⟩
  push_cast at hsum
  omega

theorem odd_pos (x : V) (ho : ¬ Even (num (G.N x))) : 1 ≤ G.t x := by
  obtain ⟨_,_,h⟩ := G.odd_miss x ho
  exact pos h

end Deletion.Frame

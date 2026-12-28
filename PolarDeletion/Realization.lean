module

public import PolarDeletion.Reduction

@[expose] public section

namespace Deletion
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem deletion_extremal_from (upper : ErdosC4.ErdosUpper)
    (q : ℕ) (hq : 2 ≤ q) (hv : Fintype.card V = q^2+q+1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hf : (cycleGraph 4).Free G)
    (he : G.edgeFinset.card = q*(q+1)^2/2) (x : V) (hx : G.degree x = q) :
    (G.induce {x}ᶜ).IsExtremal (cycleGraph 4).Free := by
  rw [isExtremal_free_iff]
  constructor
  · intro h
    exact hf (h.trans ⟨Copy.induce G {x}ᶜ⟩)
  · rw [card_edgeFinset_induce_compl_singleton, Fintype.card_compl_set]
    rw [@Fintype.card_unique ({x} : Set V), hv, Nat.add_sub_cancel]
    have hl := card_edgeFinset_deleteIncidenceSet_le_extremalNumber hf x
    rw [hv,Nat.add_sub_cancel] at hl
    refine le_antisymm hl ?_
    rw [card_edgeFinset_deleteIncidenceSet,he,hx]
    exact upper_from upper q hq

end Deletion

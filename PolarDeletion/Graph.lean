module

public import PolarDeletion.Extension
public import ProjectiveOrder.Contract

@[expose] public section

/-! Convert between ordinary simple graphs and the finite neighbourhood calculation. -/
namespace Deletion
open Finset SimpleGraph ErdosC4

variable {V : Type*}

def newAdj (G : SimpleGraph V) (S : Finset V) : Option V → Option V → Prop
  | none, none => False
  | none, some x => x ∈ S
  | some x, none => x ∈ S
  | some x, some y => G.Adj x y

def extend (G : SimpleGraph V) (S : Finset V) : SimpleGraph (Option V) where
  Adj := newAdj G S
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> first | exact h | exact SimpleGraph.Adj.symm h⟩
  loopless := ⟨by
    intro x
    cases x with
    | none => exact id
    | some i => exact G.loopless.irrefl i⟩

theorem extend_free (G : SimpleGraph V) (S : Finset V) (hc : CodegreeOne G)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ x, G.Adj i x → ¬ G.Adj j x) :
    CodegreeOne (extend G S) := by
  have hu {i j z : V} (hi : i ∈ S) (hj : j ∈ S) (h1 : G.Adj z i) (h2 : G.Adj z j) :
      i = j := by
    by_contra h
    exact hd _ hi _ hj h _ h1.symm h2.symm
  intro x y z w hn h1 h2 h3 h4
  change newAdj G S x z at h1
  change newAdj G S y z at h2
  change newAdj G S x w at h3
  change newAdj G S y w at h4
  cases x <;> cases y <;> cases z <;> cases w <;> simp only [newAdj,ne_eq,
    Option.some.injEq] at * <;> first
    | contradiction
    | exact hu h1 h3 h2 h4
    | exact hu h2 h4 h1 h3
    | exact False.elim (hd _ h1 _ h2 hn _ h3 h4)
    | exact False.elim (hd _ h3 _ h4 hn _ h1 h2)
    | exact hc hn h1 h2 h3 h4

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem degree_as_sum {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (x : W) : H.degree x = ∑ y, if H.Adj x y then (1 : ℕ) else 0 := by
  rw [← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter,← sum_filter]
  simp

theorem extend_edges (S : Finset V) [DecidableRel (extend G S).Adj] :
    (extend G S).edgeFinset.card = G.edgeFinset.card + S.card := by
  have hd (x : V) : (extend G S).degree (some x) =
      (if x ∈ S then 1 else 0) + G.degree x := by
    rw [degree_as_sum,Fintype.sum_option,degree_as_sum G]
    congr 1
    · split_ifs with h h' h' <;> first | rfl | exact (h' h).elim | exact (h h').elim
    · refine sum_congr rfl fun y _ => ?_
      split_ifs with h h' h' <;> first | rfl | exact (h' h).elim | exact (h h').elim
  have hn : (extend G S).degree none = S.card := by
    rw [degree_as_sum, Fintype.sum_option,ite_eq_right (by exact id),zero_add]
    calc
      _ = ∑ x : V, if x ∈ S then (1:ℕ) else 0 := by
        refine sum_congr rfl fun y _ => ?_
        split_ifs with h h' h' <;> first | rfl | exact (h' h).elim | exact (h h').elim
      _ = _ := by simp
  have hh := (extend G S).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_option,hn] at hh
  simp only [hd,sum_add_distrib,G.sum_degrees_eq_twice_card_edges,sum_boole] at hh
  simp at hh
  omega

theorem thin_to (m : ℕ) (hm : m ≤ G.edgeFinset.card) :
    ∃ H : SimpleGraph V, ∃ _ : DecidableRel H.Adj, H ≤ G ∧ H.edgeFinset.card = m := by
  classical
  obtain ⟨F,hF,hc⟩ := exists_subset_card_eq hm
  let H : SimpleGraph V := fromEdgeSet (F : Set (Sym2 V))
  have hs : (F : Set (Sym2 V)) ⊆ G.edgeSet := fun _ h => mem_edgeFinset.mp (hF h)
  have he : H.edgeSet = (F : Set (Sym2 V)) := by
    rw [show H = fromEdgeSet (F : Set (Sym2 V)) from rfl,edgeSet_fromEdgeSet]
    exact Set.Subset.antisymm Set.sdiff_subset (fun _ he =>
      ⟨he, G.edgeSet_subset_compl_diagSet (hs he)⟩)
  refine ⟨H,inferInstance,edgeSet_subset_edgeSet.mp (he ▸ hs),?_⟩
  have gen (K : SimpleGraph V) [DecidableRel K.Adj] (hk : K.edgeSet = ↑F) :
      K.edgeFinset.card = m := by
    have heq : K.edgeFinset = F := coe_injective (by rw [coe_edgeFinset,hk])
    rw [heq,hc]
  exact gen H he

def board (q : ℕ) (hq : 2 ≤ q) (hv : Fintype.card V = q^2+q) (hc : CodegreeOne G)
    (he : 2*G.edgeFinset.card+2*q = q*(q+1)^2+2) : Frame V where
  q := q
  two := by exact_mod_cast hq
  N := fun x => G.neighborFinset x
  sym := by
    intro x y h
    rw [G.mem_neighborFinset] at h ⊢
    exact h.symm
  loop := by simp
  thin := by
    intro x y hn
    apply sub_one
    intro z hz w hw
    simp only [mem_inter, G.mem_neighborFinset] at hz hw
    exact hc hn hz.1 hz.2 hw.1 hw.2
  size := by simp [num,hv]; ring
  mass := by
    have he' : 2*(G.edgeFinset.card : ℤ)+2*q = (q:ℤ)*(q+1)^2+2 := by exact_mod_cast he
    simp only [sum_sub_distrib,nconst,num,card_univ,hv,card_neighborFinset_eq_degree,
      ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
    push_cast
    linarith only [he']

end Deletion

module

public import PolarDeletion.Graph
public import ProjectiveOrder.Construction

@[expose] public section

namespace Deletion
open Finset SimpleGraph ErdosC4

theorem twice (q : ℕ) : 2 * edgeTarget q = q*(q+1)^2 := by
  obtain ⟨r,hr⟩ : Even (q*(q+1)^2) := by
    simpa only [pow_two, ← mul_assoc] using (Nat.even_mul_succ_self q).mul_right (q+1)
  unfold edgeTarget
  omega

theorem target_le (q : ℕ) : q ≤ edgeTarget q := by
  by_cases hq : q = 0
  · omega
  have h1 : 1 ≤ q := by omega
  have h : 2 ≤ (q+1)^2 := by nlinarith
  have h1 := Nat.mul_le_mul_left q h
  rw [← twice] at h1
  omega

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem graph_bound (upper : ErdosUpper)
    (q : ℕ) (hq : 2 ≤ q) (hv : Fintype.card V = q^2+q)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : CodegreeOne G) :
    G.edgeFinset.card ≤ edgeTarget q - q := by
  classical
  by_contra! h
  obtain ⟨H,hd,hm,he⟩ := thin_to G (edgeTarget q - q + 1) h
  have hh : CodegreeOne H := by
    intro x y z w hxy hxz hyz hxw hyw
    exact hc hxy (hm hxz) (hm hyz) (hm hxw) (hm hyw)
  have heq : 2*H.edgeFinset.card+2*q = q*(q+1)^2+2 := by
    have := target_le q
    rw [← twice]; omega
  obtain ⟨S,hS,hdis⟩ := (board H q hq hv hh heq).extension q rfl
  have hfree : (cycleGraph 4).Free (extend H S) := by
    apply (codegreeOne_iff_free_cycleGraph_four _).mp
    apply extend_free H S hh
    intro i hi j hj hn x hx hy
    exact hdis i hi j hj hn x ((H.mem_neighborFinset _ _).mpr hx)
      ((H.mem_neighborFinset _ _).mpr hy)
  have hu := card_edgeFinset_le_extremalNumber hfree
  rw [Fintype.card_option,hv,extend_edges,hS] at hu
  have ht := upper q hq
  unfold planeOrder at ht
  omega

theorem upper_from (upper : ErdosUpper) (q : ℕ) (hq : 2 ≤ q) :
    extremalNumber (q^2+q) (cycleGraph 4) ≤ edgeTarget q - q := by
  have h := (extremalNumber_le_iff (V := Fin (q^2+q)) (cycleGraph 4) (edgeTarget q-q)).mpr
  rw [Fintype.card_fin] at h
  apply h
  intro G _ hfree
  exact graph_bound upper q hq (Fintype.card_fin _) G
    ((codegreeOne_iff_free_cycleGraph_four G).mpr hfree)

theorem lower_prime_power (q : ℕ) (hq : IsPrimePow q) :
    edgeTarget q - q ≤ extremalNumber (q^2+q) (cycleGraph 4) := by
  classical
  obtain ⟨G,hc,he⟩ := exists_graph_on_fin_of_primePow q hq
  have hf := (codegreeOne_iff_free_cycleGraph_four G).mp hc
  have hCard : Nat.card G.edgeSet = G.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
  rw [hCard, ← twice] at he
  have hx : ∃ x, G.degree x ≤ q := by
    by_contra! hn
    have hh : ∑ _x : Fin (q^2+q+1), (q+1) ≤ ∑ x, G.degree x :=
      sum_le_sum fun x _ => hn x
    rw [G.sum_degrees_eq_twice_card_edges,he,twice,sum_const,nsmul_eq_mul,
      card_univ,Fintype.card_fin] at hh
    nlinarith
  obtain ⟨x,hx⟩ := hx
  have hh := card_edgeFinset_deleteIncidenceSet_le_extremalNumber hf x
  rw [Fintype.card_fin, Nat.add_sub_cancel, card_edgeFinset_deleteIncidenceSet] at hh
  omega

end Deletion

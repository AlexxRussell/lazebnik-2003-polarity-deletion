module

public import PolarDeletion.DeletionQuestion
public import ProjectiveOrder.Contract
public import ProjectiveOrder.Construction

@[expose] public section

/-! Incidence formulation. The line labelled by a point is its polar.
The hypotheses describe incidence, with no assumed edge counts or graph bounds. -/
namespace Deletion
open SimpleGraph Finset

structure Orthogonal (V : Type*) [Fintype V] [DecidableEq V] (q : ℕ) where
  line : V → Finset V
  order : Fintype.card V = q^2+q+1
  length : ∀ i, (line i).card = q+1
  reciprocal : ∀ {i j}, i ∈ line j → j ∈ line i
  meet : ∀ {i j}, i ≠ j → ∃! z, z ∈ line i ∧ z ∈ line j
  absolute : (univ.filter fun i => i ∈ line i).card = q+1

namespace Orthogonal
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (P : Orthogonal V q)

def graph : SimpleGraph V where
  Adj x y := x ≠ y ∧ y ∈ P.line x
  symm := ⟨fun _ _ h => ⟨h.1.symm, P.reciprocal h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel P.graph.Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ y ∈ P.line x))

theorem degree (i : V) :
    P.graph.degree i + (if i ∈ P.line i then 1 else 0) = q+1 := by
  have h : P.graph.neighborFinset i = (P.line i).erase i := by
    ext j
    rw [mem_neighborFinset, mem_erase]
    change (i ≠ j ∧ j ∈ P.line i) ↔ j ≠ i ∧ j ∈ P.line i
    rw [ne_comm]
  rw [← card_neighborFinset_eq_degree,h]
  by_cases hi : i ∈ P.line i
  · rw [ite_eq_left hi, card_erase_add_one hi, P.length]
  · rw [ite_eq_right hi, erase_eq_of_notMem hi, P.length, add_zero]

theorem edges : 2 * P.graph.edgeFinset.card = q*(q+1)^2 := by
  have h := sum_congr (s₁ := (univ : Finset V)) rfl fun i _ => P.degree i
  rw [sum_add_distrib, P.graph.sum_degrees_eq_twice_card_edges, sum_boole,
      P.absolute, sum_const, nsmul_eq_mul, card_univ, P.order] at h
  nlinarith only [h]

theorem free : (cycleGraph 4).Free P.graph := by
  apply (ErdosC4.codegreeOne_iff_free_cycleGraph_four _).mp
  intro x y z w hxy hxz hyz hxw hyw
  obtain ⟨a, _, ha⟩ := P.meet hxy
  exact (ha z ⟨hxz.2, hyz.2⟩).trans (ha w ⟨hxw.2, hyw.2⟩).symm

theorem delete_from (h : DeletionQuestion.Delete V) (hq : 2 ≤ q)
    (x : V) (hx : x ∈ P.line x) :
    (P.graph.induce {x}ᶜ).IsExtremal (cycleGraph 4).Free := by
  apply h q hq P.order P.graph P.free P.edges x
  have hd := P.degree x
  rw [ite_eq_left hx] at hd
  exact Nat.add_right_cancel hd

end Orthogonal

open ErdosC4.Polarity
variable (K : Type*) [Field K] [DecidableEq K] [Fintype K]

/-- The incidence hypotheses are realised by the classical plane over any finite field. -/
def fieldPlane : Orthogonal (Point K) (Fintype.card K) where
  line := row
  order := Point.card
  length := card_row
  reciprocal h := mem_row.mpr (inc_symm (mem_row.mp h))
  meet h := by simpa only [mem_row] using existsUnique_common_inc h
  absolute := by
    have ha : (univ.filter fun i : Point K => i ∈ row i) = absolutePoints K := by
      ext i
      simp
    rw [ha, card_absolutePoints]

theorem fieldGraph : (fieldPlane K).graph = ErdosC4.Polarity.graph K := by
  ext i j
  change (i ≠ j ∧ j ∈ row i) ↔ i ≠ j ∧ inc i j
  rw [mem_row]

theorem finite_field_from (h : DeletionQuestion.Delete (Point K))
    (x : Point K) (hx : x ∈ absolutePoints K) :
    ((ErdosC4.Polarity.graph K).induce {x}ᶜ).IsExtremal (cycleGraph 4).Free := by
  have hf : (cycleGraph 4).Free (ErdosC4.Polarity.graph K) := by
    rw [← fieldGraph K]
    exact (fieldPlane K).free
  apply h (Fintype.card K) Fintype.one_lt_card Point.card (ErdosC4.Polarity.graph K)
    hf twice_card_edges x
  have hd := degree_add_absolute_indicator x
  rw [ite_eq_left (mem_absolutePoints.mp hx)] at hd
  exact Nat.add_right_cancel hd

end Deletion

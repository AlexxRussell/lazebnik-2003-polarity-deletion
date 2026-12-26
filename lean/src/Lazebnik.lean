import Realization
import PolarLines
import ErdosC4.Main

/-! Lazebnik's deletion question, as stated before Theorem 1 in Firke, Kosek,
Nash and Williford and in Problem 7.1 of Chen, Zhang and Zhang. -/

namespace Deletion
open SimpleGraph

/-- The all-integer upper bound. A copy of the cycle may have chords. -/
theorem lazebnik_upper (q : ℕ) (hq : 2 ≤ q) :
    extremalNumber (q^2+q) (cycleGraph 4) ≤ q*(q+1)^2/2-q :=
  upper_from ErdosC4.erdosUpper q hq

/-- The sharp value whenever q is a prime power. -/
theorem lazebnik_prime_power (q : ℕ) (hq : IsPrimePow q) :
    extremalNumber (q^2+q) (cycleGraph 4) = q*(q+1)^2/2-q := by
  have hq2 : 2 ≤ q := by
    have := hq.ne_zero
    have := hq.ne_one
    omega
  exact le_antisymm (lazebnik_upper q hq2) (lower_prime_power q hq)

/-- Deletion from any full-order graph meeting the standard edge count. -/
theorem lazebnik_deletion {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (hq : 2 ≤ q) (hv : Fintype.card V = q^2+q+1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hf : (cycleGraph 4).Free G)
    (he : G.edgeFinset.card = q*(q+1)^2/2) (x : V) (hx : G.degree x = q) :
    (G.induce {x}ᶜ).IsExtremal (cycleGraph 4).Free :=
  deletion_extremal_from ErdosC4.erdosUpper q hq hv G hf he x hx

theorem checked_upper : DeletionQuestion.Upper := by
  intro q hq
  have h := lazebnik_upper q hq
  have h1 := target_le q
  have h2 := twice q
  unfold ErdosC4.edgeTarget at h1 h2
  omega

theorem checked_sharp : DeletionQuestion.Sharp := by
  intro q hq
  have h := lazebnik_prime_power q hq
  have h1 := target_le q
  have h2 := twice q
  unfold ErdosC4.edgeTarget at h1 h2
  omega

theorem checked_delete (V : Type*) [Fintype V] [DecidableEq V] :
    DeletionQuestion.Delete V := by
  intro q hq hv G inst hf he x hx
  exact lazebnik_deletion q hq hv G hf (by omega) x hx

/-- Two sample orders beyond the small graph tables, including a nonprime. -/
theorem samples :
    extremalNumber 56 (cycleGraph 4) = 217 ∧
    extremalNumber 90 (cycleGraph 4) = 441 := by
  constructor
  · have hp : IsPrimePow (7 : ℕ) := (isPrimePow_nat_iff 7).2 ⟨7,1,by decide,by decide,rfl⟩
    have h := lazebnik_prime_power 7 hp
    rw [show 7^2+7 = (56 : ℕ) by decide, show 7*(7+1)^2/2-7 = (217 : ℕ) by decide] at h
    exact h
  · have hp : IsPrimePow (9 : ℕ) := (isPrimePow_nat_iff 9).2 ⟨3,2,by decide,by decide,rfl⟩
    have h := lazebnik_prime_power 9 hp
    rw [show 9^2+9 = (90 : ℕ) by decide, show 9*(9+1)^2/2-9 = (441 : ℕ) by decide] at h
    exact h

/-- The literal geometric deletion statement for any orthogonal polarity. -/
theorem lazebnik_absolute {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (P : Orthogonal V q) (hq : 2 ≤ q) (x : V) (hx : x ∈ P.line x) :
    (P.graph.induce {x}ᶜ).IsExtremal (SimpleGraph.cycleGraph 4).Free :=
  P.delete_from (checked_delete V) hq x hx

/-- Every absolute point of the classical finite-field construction works. -/
theorem lazebnik_field (K : Type*) [Field K] [DecidableEq K] [Fintype K]
    (x : ErdosC4.Polarity.Point K) (hx : x ∈ ErdosC4.Polarity.absolutePoints K) :
    ((ErdosC4.Polarity.graph K).induce {x}ᶜ).IsExtremal (SimpleGraph.cycleGraph 4).Free :=
  finite_field_from K (checked_delete _) x hx

end Deletion

#print axioms Deletion.lazebnik_absolute
#print axioms Deletion.lazebnik_field

#print axioms Deletion.lazebnik_upper
#print axioms Deletion.lazebnik_prime_power
#print axioms Deletion.lazebnik_deletion
#print axioms Deletion.checked_upper
#print axioms Deletion.checked_sharp
#print axioms Deletion.checked_delete
#print axioms Deletion.samples
#print axioms ErdosC4.erdosUpper
#print axioms ErdosC4.exists_graph_on_fin_of_primePow

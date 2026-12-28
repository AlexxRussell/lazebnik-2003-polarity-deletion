module

public import PolarDeletion

@[expose] public section

namespace Deletion

theorem upper_bound :
  ∀ q : ℕ, 2 ≤ q →
    2 * SimpleGraph.extremalNumber (q ^ 2 + q) (SimpleGraph.cycleGraph 4) + 2 * q ≤
      q * (q + 1) ^ 2 := by
  exact checked_upper

theorem prime_power_equality :
  ∀ q : ℕ, IsPrimePow q →
    2 * SimpleGraph.extremalNumber (q ^ 2 + q) (SimpleGraph.cycleGraph 4) + 2 * q =
      q * (q + 1) ^ 2 := by
  exact checked_sharp

theorem degree_q_deletion (V : Type*) [Fintype V] [DecidableEq V] :
  ∀ (q : ℕ), 2 ≤ q → Fintype.card V = q ^ 2 + q + 1 →
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
    (SimpleGraph.cycleGraph 4).Free G → 2 * G.edgeFinset.card = q * (q + 1) ^ 2 →
  ∀ x : V, G.degree x = q →
    (G.induce {x}ᶜ).IsExtremal (SimpleGraph.cycleGraph 4).Free := by
  exact checked_delete V

theorem absolute_point_deletion :
    ∀ (V : Type*) [Fintype V] [DecidableEq V] (q : ℕ),
    2 ≤ q → Fintype.card V = q^2 + q + 1 →
    ∀ L : V → Finset V,
    (∀ i, (L i).card = q+1) →
    (∀ i j, i ∈ L j ↔ j ∈ L i) →
    (∀ i j, i ≠ j → ∃! z, z ∈ L i ∧ z ∈ L j) →
    (Finset.univ.filter fun i => i ∈ L i).card = q+1 →
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ i j, G.Adj i j ↔ i ≠ j ∧ i ∈ L j) →
    ∀ x : V, x ∈ L x →
    (G.induce {x}ᶜ).IsExtremal (SimpleGraph.cycleGraph 4).Free := by
  intro V _ _ q hq hn L size sym meet diag G inst adj x hx
  let P : Deletion.Orthogonal V q := {
    line := L
    order := hn
    length := size
    reciprocal := fun {i j} h => (sym i j).mp h
    meet := fun {i j} h => meet i j h
    absolute := diag
  }
  have same : G = P.graph := by
    ext i j
    change G.Adj i j ↔ (i ≠ j ∧ j ∈ L i)
    rw [adj i j, sym i j]
  subst G
  have hinst : inst = (fun i j => inferInstanceAs (Decidable (i ≠ j ∧ j ∈ P.line i))) :=
    Subsingleton.elim _ _
  subst inst
  exact lazebnik_absolute P hq x hx

end Deletion

#print axioms Deletion.upper_bound
#print axioms Deletion.prime_power_equality
#print axioms Deletion.degree_q_deletion
#print axioms Deletion.absolute_point_deletion

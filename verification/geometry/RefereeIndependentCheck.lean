import DirectDeletion

namespace RefereeIndependentCheck

theorem frozen_target_binding : ∀ (V : Type*) [Fintype V] [DecidableEq V] (q : ℕ),
    2 ≤ q → Fintype.card V = q^2 + q + 1 →
    ∀ L : V → Finset V,
    (∀ i, (L i).card = q+1) →
    (∀ i j, i ∈ L j ↔ j ∈ L i) →
    (∀ i j, i ≠ j → ∃! z, z ∈ L i ∧ z ∈ L j) →
    (Finset.univ.filter fun i => i ∈ L i).card = q+1 →
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ i j, G.Adj i j ↔ i ≠ j ∧ i ∈ L j) →
    ∀ x : V, G.degree x = q →
    (G.induce {x}ᶜ).IsExtremal (SimpleGraph.cycleGraph 4).Free :=
  direct_deletion

end RefereeIndependentCheck

#print axioms RefereeIndependentCheck.frozen_target_binding

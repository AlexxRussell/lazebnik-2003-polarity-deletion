module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

@[expose] public section

/-!
# Lazebnik's deletion question

The forbidden four-cycle is a subgraph, so a copy may have chords. The
counts are doubled to avoid division or subtraction in natural numbers.
In the incidence statement, L i is the polar line of i. Reciprocity and
the unique meeting point of distinct lines describe the polarity. Its
q + 1 self-incident points are the absolute points.
-/

namespace Deletion

/-- The upper bound holds for every integer q at least two. -/
theorem upper_bound :
  ∀ q : ℕ, 2 ≤ q →
    2 * SimpleGraph.extremalNumber (q ^ 2 + q) (SimpleGraph.cycleGraph 4) + 2 * q ≤
      q * (q + 1) ^ 2 := by
  sorry

/-- The bound is attained at every prime power. -/
theorem prime_power_equality :
  ∀ q : ℕ, IsPrimePow q →
    2 * SimpleGraph.extremalNumber (q ^ 2 + q) (SimpleGraph.cycleGraph 4) + 2 * q =
      q * (q + 1) ^ 2 := by
  sorry

/-- In a four-cycle-free graph of the stated full order and size,
deleting any vertex of degree q leaves an extremal graph. -/
theorem degree_q_deletion (V : Type*) [Fintype V] [DecidableEq V] :
  ∀ (q : ℕ), 2 ≤ q → Fintype.card V = q ^ 2 + q + 1 →
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
    (SimpleGraph.cycleGraph 4).Free G → 2 * G.edgeFinset.card = q * (q + 1) ^ 2 →
  ∀ x : V, G.degree x = q →
    (G.induce {x}ᶜ).IsExtremal (SimpleGraph.cycleGraph 4).Free := by
  sorry

/-- Deleting any absolute point of an orthogonal polarity graph gives
an extremal four-cycle-free graph. The hypotheses specify incidence alone
and how it defines adjacency away from the diagonal. -/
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
  sorry

end Deletion

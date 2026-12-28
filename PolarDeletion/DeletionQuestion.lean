module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

@[expose] public section

/-! Statements in Mathlib alone. The doubled forms avoid rounded division
and truncated subtraction. The cycle is required as a subgraph. -/

namespace DeletionQuestion

def Upper : Prop :=
  ∀ q : ℕ, 2 ≤ q →
    2 * SimpleGraph.extremalNumber (q ^ 2 + q) (SimpleGraph.cycleGraph 4) + 2 * q ≤
      q * (q + 1) ^ 2

def Sharp : Prop :=
  ∀ q : ℕ, IsPrimePow q →
    2 * SimpleGraph.extremalNumber (q ^ 2 + q) (SimpleGraph.cycleGraph 4) + 2 * q =
      q * (q + 1) ^ 2

def Delete (V : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (q : ℕ), 2 ≤ q → Fintype.card V = q ^ 2 + q + 1 →
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
    (SimpleGraph.cycleGraph 4).Free G → 2 * G.edgeFinset.card = q * (q + 1) ^ 2 →
  ∀ x : V, G.degree x = q →
    (G.induce {x}ᶜ).IsExtremal (SimpleGraph.cycleGraph 4).Free

end DeletionQuestion

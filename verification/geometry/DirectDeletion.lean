import Lazebnik

/-! Problem 7.1 with a point-labelled family of polar lines and an arbitrary
simple graph representing the incidence relation away from the diagonal.
The statement assumes neither the forbidden subgraph nor an edge count. -/

theorem direct_deletion :
    ∀ (V : Type*) [Fintype V] [DecidableEq V] (q : ℕ),
    2 ≤ q → Fintype.card V = q^2 + q + 1 →
    ∀ L : V → Finset V,
    (∀ i, (L i).card = q+1) →
    (∀ i j, i ∈ L j ↔ j ∈ L i) →
    (∀ i j, i ≠ j → ∃! z, z ∈ L i ∧ z ∈ L j) →
    (Finset.univ.filter fun i => i ∈ L i).card = q+1 →
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ i j, G.Adj i j ↔ i ≠ j ∧ i ∈ L j) →
    ∀ x : V, G.degree x = q →
    (G.induce {x}ᶜ).IsExtremal (SimpleGraph.cycleGraph 4).Free := by
  intro V _ _ q hq hn L size sym meet diag G inst adj x deg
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
  exact Deletion.checked_delete V q hq hn P.graph P.free P.edges x deg

#print axioms direct_deletion

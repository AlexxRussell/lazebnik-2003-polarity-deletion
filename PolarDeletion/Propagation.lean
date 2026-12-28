module

public import PolarDeletion.Pencil

@[expose] public section

namespace Deletion.Frame
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Frame V)

/-- If almost all the capacity of a cover is used, every centre is forced. -/
theorem force {i y : V} {D : Finset V} (hy : y ∈ G.Z) (him : i ∈ G.Y y)
    (hc : ∀ z ∈ G.R i, ∃ j ∈ D, z ∈ G.N j)
    (hl : G.q*(num D-1)+2+(G.t y-num D) ≤ G.r i)
    (ht : G.t y ≤ G.q-1) : D ⊆ G.M y := by
  have hh : ∀ j ∈ D, num (G.N j ∩ G.R i) ≤ G.q :=
    fun j _ => (nle (inter_subset_inter (Subset.refl _) inter_subset_right)).trans (G.xcap j)
  have hv := G.two_covers hc (fun _ hz => G.cover hy him hz) hh
  have ha := part_num D (G.M y)
  have hb := part_num (G.M y) D
  rw [inter_comm] at hb
  change G.r i ≤ _ at hv
  unfold t at hl ht
  intro v hx
  by_contra hn
  have hp : 1 ≤ num (D \ G.M y) := pos (mem_sdiff.mpr ⟨hx,hn⟩)
  have hl' : num (G.M y \ D) = num (D \ G.M y) + num (G.M y) - num D := by omega
  rw [hl',show num (D ∩ G.M y) = num D-num (D \ G.M y) by omega] at hv
  have h1 : 0 ≤ num (D \ G.M y) - 1 := by omega
  have h2 : num (D \ G.M y) + num (G.M y) - num D + 1 - G.q ≤ 0 := by
    have := nn (D ∩ G.M y)
    omega
  linarith only [hl,hv,mul_nonpos_of_nonneg_of_nonpos h1 h2]

theorem keep {i y : V} (hi : i ∈ G.C) (hy : y ∈ G.X i) :
    G.q*(G.u i-1)+2+G.b i+(G.t y-G.u i) ≤ G.r i := by
  have hl : ∀ z ∈ G.X i, -1 ≤ G.t z-G.s i := by
    intro z hz
    have ht := G.tF (G.CP hi) hz
    unfold u at ht
    omega
  have h := sum_lb (f := fun z => G.t z-G.s i) hl hy
  rw [G.sizeX] at h
  linarith only [h,G.weighted (G.CP hi),show G.u i = G.s i-1 from rfl]

theorem keep_t {i y : V} (hi : i ∈ G.C) (hy : y ∈ G.X i) :
    G.t y ≤ G.q-2-G.n i - ∑ j ∈ G.J i, G.b j := by
  have h := G.keep hi hy
  rw [b] at h
  linarith only [h,G.Rcap hi]

theorem Jsum_nn {i : V} (hi : i ∈ G.C) : 0 ≤ ∑ j ∈ G.J i, G.b j :=
  sum_nonneg fun _ hj => G.nn_b (G.JP hi hj)

theorem propJ {i y : V} (hi : i ∈ G.C) (hy : y ∈ G.X i) : G.J i ⊆ G.M y := by
  obtain ⟨h1,h2⟩ := G.inX.mp hy
  refine G.force h2 (G.inY.mpr ⟨G.sym h1,G.CP hi⟩) (G.Jcover hi) ?_ ?_
  · rw [G.Jsize hi]
    linarith only [G.keep hi hy,G.bC hi]
  · linarith only [G.keep_t hi hy,G.nn_n i,G.Jsum_nn hi]

theorem JX {i j : V} (hi : i ∈ G.C) (hj : j ∈ G.J i) : G.X i ⊆ G.R j := by
  intro z hz
  exact G.inR.mpr ⟨G.rev (G.propJ hi hz hj),(G.inX.mp hz).2⟩

theorem Jforced {i j : V} (hi : i ∈ G.C) (hj : j ∈ G.J i)
    (hc : j ∈ G.C) (hbig : G.u j < G.q-G.b i) : i ∈ G.J j := by
  by_contra hn
  have h : num (G.X i) ≤ num (G.J j) :=
    G.cover_bound inter_subset_left hn (fun z hz => G.Jcover hc z (G.JX hi hj hz))
  rw [G.Jsize hc, G.sizeX] at h
  omega

end Deletion.Frame

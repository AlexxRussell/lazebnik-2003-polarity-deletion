module

public import PolarDeletion.Raw

@[expose] public section

namespace Deletion.Frame
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Frame V)

noncomputable def J (i : V) : Finset V := by
  classical
  exact if h : i ∈ G.C then G.M (Classical.choose (G.inC.mp h)) else ∅

theorem chosen {i : V} (hi : i ∈ G.C) :
    ∃ x, G.priv x i ∧ G.J i = G.M x := by
  classical
  refine ⟨_, Classical.choose_spec (G.inC.mp hi), ?_⟩
  unfold J; rw [dite_eq_left hi]

theorem Jsize {i : V} (hi : i ∈ G.C) : num (G.J i) = G.u i := by
  obtain ⟨x,hx,h⟩ := G.chosen hi
  rw [h]; exact G.priv_t hx

theorem JP {i : V} (hi : i ∈ G.C) : G.J i ⊆ G.P := by
  obtain ⟨x,hx,h⟩ := G.chosen hi
  rw [h]; exact G.priv_misses hx

theorem Jcover {i : V} (hi : i ∈ G.C) :
    ∀ z ∈ G.R i, ∃ j ∈ G.J i, z ∈ G.N j := by
  obtain ⟨x,hx,h⟩ := G.chosen hi
  rw [h]; exact fun _ hz => G.cover hx.1 (G.priv_mem hx) hz

theorem Rcap {i : V} (hi : i ∈ G.C) :
    G.r i ≤ G.q*G.u i-∑ j ∈ G.J i, G.b j := by
  obtain ⟨x,hx,h⟩ := G.chosen hi
  have hh := G.r_le hx.1 (G.priv_mem hx)
  rw [← h] at hh
  simp only [G.sizeX,sum_sub_distrib,nconst,G.Jsize hi] at hh
  rwa [mul_comm]

theorem pencil_aux {i k y : V} (hi : i ∈ G.C) (hy : G.priv y k) (hne : i ≠ k) :
    k ∈ G.M i ∧ num (G.N y ∩ G.R i) = G.u i ∧ num (G.N i ∩ G.M y) = 0 := by
  have h1 : num (G.N y ∩ G.R i) ≤ num (G.J i) := by
    refine G.cover_bound inter_subset_left (fun h => G.nz (G.JP hi h) hy.1) ?_
    exact fun _ hz => G.Jcover hi _ (mem_inter.mp hz).2
  rw [G.Jsize hi] at h1
  have h2 := G.splitB hy.1 (G.CP hi)
  rw [hy.2,sum_singleton,G.Boff hne] at h2
  have := nn (G.N i ∩ G.M y)
  have hb := bit_bounds (G.M i) k
  unfold u at *
  exact ⟨mem1 (by omega), by omega, by omega⟩

theorem pencil {i k : V} (hi : i ∈ G.C) (hk : k ∈ G.C) (hne : i ≠ k) :
    k ∈ G.M i := by
  obtain ⟨y,hy⟩ := G.inC.mp hk
  exact (G.pencil_aux hi hy hne).1

theorem pencil_disj (i : V) (hi : i ∈ G.C) (k : V) (hk : k ∈ G.C)
    (hne : i ≠ k) (z : V) (hz : z ∈ G.N i) : z ∉ G.N k :=
  G.nohit (G.pencil hi hk hne) hz

theorem Xdisj (i : V) (hi : i ∈ G.C) (k : V) (hk : k ∈ G.C)
    (hne : i ≠ k) (z : V) (hz : z ∈ G.X i) (hz' : z ∈ G.X k) : False :=
  G.pencil_disj i hi k hk hne z (G.inX.mp hz).1 (G.inX.mp hz').1

theorem Ydisj (i : V) (hi : i ∈ G.C) (k : V) (hk : k ∈ G.C)
    (hne : i ≠ k) (z : V) (hz : z ∈ G.Y i) (hz' : z ∈ G.Y k) : False :=
  G.pencil_disj i hi k hk hne z (G.inY.mp hz).1 (G.inY.mp hz').1

theorem Cthin (x : V) : num (G.N x ∩ G.C) ≤ 1 := by
  apply sub_one
  intro i hi k hk
  obtain ⟨h1,h2⟩ := mem_inter.mp hi
  obtain ⟨h3,h4⟩ := mem_inter.mp hk
  by_contra hn
  exact G.pencil_disj _ h2 _ h4 hn x (G.sym h1) (G.sym h3)

theorem Tthin (x : V) : num (G.N x ∩ G.T) ≤ 1 :=
  (nle (inter_subset_inter (Subset.refl _) G.TC)).trans (G.Cthin x)

theorem Jdisj (i : V) (hi : i ∈ G.C) (k : V) (hk : k ∈ G.C)
    (hne : i ≠ k) (j : V) (hj : j ∈ G.J i) (hj' : j ∈ G.J k) : False := by
  obtain ⟨y,hy,h⟩ := G.chosen hk
  rw [h] at hj'
  have hu := (G.pencil_aux hi hy hne).2.1
  have hv : num (G.N y ∩ G.R i) ≤ num ((G.J i).erase j) := by
    refine G.cover_bound inter_subset_left (fun hm =>
      G.nz (G.JP hi (mem_of_mem_erase hm)) hy.1) ?_
    intro z hz
    obtain ⟨w,hw,hz'⟩ := G.Jcover hi z (mem_inter.mp hz).2
    have hn : w ≠ j := by rintro rfl; exact G.nohit hj' (mem_inter.mp hz).1 hz'
    exact ⟨w,mem_erase.mpr ⟨hn,hw⟩,hz'⟩
  have hh := remove_one (G.J i) j
  rw [b1 hj,G.Jsize hi] at hh
  omega

theorem JY {i k j : V} (hi : i ∈ G.C) (hk : k ∈ G.C) (hj : j ∈ G.J i) :
    j ∉ G.N k := by
  obtain ⟨y,hy,h⟩ := G.chosen hi
  rw [h] at hj
  intro h0
  by_cases he : k = i
  · subst k
    exact G.nohit hj (G.inY.mp (G.priv_mem hy)).1 (G.sym h0)
  have h1 := (G.pencil_aux hk hy he).2.2
  have h2 := one_le_inter h0 hj
  omega

theorem Tclear {i : V} (hi : i ∈ G.T) : G.R i = ∅ := by
  have hz := G.Jsize (G.TC hi)
  rw [(G.inT.mp hi).2] at hz
  apply eq_empty_of_forall_notMem
  intro z hx
  obtain ⟨j,hj,_⟩ := G.Jcover (G.TC hi) z hx
  rw [empty_of_zero hz] at hj
  exact notMem_empty _ hj

theorem Tnotmiss {x i : V} (hx : x ∈ G.Z) (hi : i ∈ G.T) : i ∉ G.M x := by
  intro h
  have hm : x ∈ G.R i := G.inR.mpr ⟨G.rev h,hx⟩
  rw [G.Tclear hi] at hm
  exact notMem_empty _ hm

theorem Tdegree {i : V} (hi : i ∈ G.T) : 1 ≤ G.n i := by
  have hdeg : num (G.N i) = G.q := by rw [G.degree,G.Tweight hi]; omega
  obtain ⟨y,hy,hm⟩ := G.odd_miss i (by rw [hdeg]; exact G.odd)
  have hp : y ∈ G.P := by
    by_contra hn
    have hz : y ∈ G.Z := G.full.mpr (by rw [G.low] at hn; have := G.cap y; omega)
    exact G.Tnotmiss hz hi (G.rev hm)
  exact pos (G.inY.mpr ⟨hy,hp⟩)

theorem bC {i : V} (hi : i ∈ G.C) : 1 ≤ G.b i := by
  by_cases h : G.u i = 0
  · have := G.Tdegree (G.inT.mpr ⟨hi,h⟩); unfold b; omega
  · have := G.un (G.CP hi); have := G.nn_n i; unfold b; omega

end Deletion.Frame

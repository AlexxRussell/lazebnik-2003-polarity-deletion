module

public import PolarDeletion.Overlap

@[expose] public section

namespace Deletion.Frame
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Frame V)

noncomputable def rem (j z : V) := (G.Y z \ G.T).erase j
noncomputable def wt (j z : V) := ∑ i ∈ G.rem j z, G.s i
theorem wt0 (j z : V) : 0 ≤ G.wt j z := sum_nonneg fun _ _ => G.cap _

theorem trim (j : V) (D : Finset V) :
    (∑ v ∈ D, G.s v) ≤ (∑ v ∈ D.erase j, G.s v)+G.s j := by
  by_cases h : j ∈ D
  · exact (sum_erase_add D G.s h).symm.le
  · rw [erase_eq_of_notMem h]
    exact le_add_of_nonneg_right (G.cap j)

theorem wt_lower {j z : V} (hz : z ∈ G.Z) : G.t z-G.s j ≤ G.wt j z := by
  have h : (∑ v ∈ G.Y z ∩ G.T, G.s v) ≤ 1 := by
    have hx : G.Y z ∩ G.T = G.N z ∩ G.T := by
      ext i
      simp only [inY,mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,G.TP h.2⟩,h.2⟩⟩
    rw [hx,sum_congr (s₁ := G.N z ∩ G.T) (f := G.s) (g := fun _ => (1:ℤ)) rfl
      (fun _ hv => G.Tweight (mem_inter.mp hv).2),nsum]
    exact G.Tthin z
  rw [G.tZ hz,a,← part_sum (G.Y z) G.T]
  unfold wt rem
  linarith only [h,G.trim j (G.Y z \ G.T)]

theorem wt_upper {j : V} (hj : j ∉ G.T) :
    ∑ z ∈ G.X j, G.wt j z ≤ 2*G.q-2-num G.T-G.s j := by
  have hu : (∑ z ∈ G.X j, G.wt j z) ≤ ∑ v ∈ (G.P \ G.T).erase j, G.s v := by
    refine disj_bound (F := G.rem j) ?_ ?_ G.s (fun _ _ => G.cap _)
    · intro z hz y hy hn k hk hk'
      have hs (w : V) (h : k ∈ G.rem j w) : k ∈ (G.Y w).erase j :=
        mem_erase.mpr ⟨(mem_erase.mp h).1,(mem_sdiff.mp (mem_of_mem_erase h)).1⟩
      exact G.other_disj j z hz y hy hn k (hs z hk) (hs y hk')
    · intro z hz k hk
      obtain ⟨h1,h2⟩ := mem_erase.mp hk
      obtain ⟨h3,h4⟩ := mem_sdiff.mp h2
      exact mem_erase.mpr ⟨h1,mem_sdiff.mpr ⟨(G.inY.mp h3).2,h4⟩⟩
  have ht := wtPart G.TP G.s
  rw [G.sP, sum_congr (s₁ := G.T) (f := G.s) (g := fun _ => (1:ℤ)) rfl
    (fun _ hv => G.Tweight hv), nsum] at ht
  by_cases hm : j ∈ G.P
  · have hh := sum_erase_add (G.P \ G.T) G.s (mem_sdiff.mpr ⟨hm,hj⟩)
    linarith only [hu,ht,hh]
  · have hz : G.s j = 0 := by have := G.cap j; rw [G.low] at hm; omega
    rw [erase_eq_of_notMem (show j ∉ G.P \ G.T from fun h => hm (mem_sdiff.mp h).1)] at hu
    linarith only [hu,ht,hz]

theorem four_mass {j : V} (hj : j ∉ G.T) {D E : Finset V} {a b : ℤ}
    (hD : D ⊆ G.X j) (hE : E ⊆ G.X j) (hde : Disjoint D E)
    (hd : 2 ≤ num D) (he : 2 ≤ num E)
    (ha : ∀ z ∈ D, a ≤ G.t z) (hb : ∀ z ∈ E, b ≤ G.t z) :
    2*a+2*b-4*G.s j ≤ 2*G.q-2-num G.T-G.s j := by
  have hp (R : Finset V) (l : ℤ) (hs : R ⊆ G.X j) (hn : 2 ≤ num R)
      (hl : ∀ z ∈ R, l ≤ G.t z) : 2*l-2*G.s j ≤ ∑ z ∈ R, G.wt j z := by
    obtain ⟨x,hx,y,hy,hxy⟩ := pair_of_two hn
    have ht := twoTerms hx hy hxy (G.wt j) (fun z _ => G.wt0 j z)
    linarith only [ht,hl x hx,hl y hy,G.wt_lower (j := j) (G.inX.mp (hs hx)).2,
      G.wt_lower (j := j) (G.inX.mp (hs hy)).2]
  have hu := total_ge (union_subset hD hE) (G.wt j) (fun z _ => G.wt0 j z)
  rw [sum_union hde] at hu
  linarith only [hu,G.wt_upper hj,hp D a hD hd ha,hp E b hE he hb]

namespace Double
variable {G} {x i k : V} (d : G.Double x i k)
include d

theorem final (hsmall : num G.C < G.q) : False := by
  obtain ⟨j,hj,hm⟩ := d.maximum
  obtain ⟨h2,hd,hg⟩ := d.max_bounds hj hm
  have hnt : j ∉ G.T := fun h => G.Tnotmiss d.full h hj
  have hdisj : Disjoint (G.R k ∩ G.X j) ((G.R i \ G.R k) ∩ G.X j) :=
    disjoint_left.mpr fun _ hk hi => (mem_sdiff.mp (mem_inter.mp hi).1).2 (mem_inter.mp hk).1
  have hw := G.four_mass hnt inter_subset_right inter_subset_right hdisj h2 (d.exclusive hj)
    (a := G.q-G.b i) (b := G.q-G.b k-G.gap k j)
    (fun _ hz => d.witnessK (mem_inter.mp hz).1) (fun _ hz => witnessI hz)
  have hl := G.g_lb d.full
  rw [d.numx,d.pair,sum_insert (by simp [d.distinct]),sum_singleton] at hl
  have ha := G.na i
  have hb := G.na k
  have hc := nle G.TC
  unfold b u at hw
  rw [d.unit] at hw
  by_cases hv : 0 < G.g x
  · have hp : G.M x ⊆ G.P := by
      intro v h
      by_contra hn
      have hz : v ∈ G.Z := G.full.mpr (by rw [G.low] at hn; have := G.cap v; omega)
      have he := G.inR.mpr ⟨h,hz⟩
      rw [G.g_clear hv] at he
      exact notMem_empty _ he
    rw [inter_eq_left.mpr hp] at hl
    have hs := sum_lb (D := G.M x) (f := G.s) (a := 1) (fun _ h => G.lo1 (hp h)) hj
    rw [show num (G.M x) = G.s i from d.tx] at hs
    have ht := G.g_le d.full
    omega
  · have hj0 : G.s j ≤ ∑ v ∈ G.M x ∩ G.P, G.s v := by
      by_cases h : j ∈ G.P
      · have hs := total_ge (singleton_subset_iff.mpr (mem_inter.mpr ⟨hj,h⟩)) G.s
          (fun _ _ => G.cap _)
        rwa [sum_singleton] at hs
      · rw [G.low] at h
        exact le_trans (le_of_not_gt h) (sum_nonneg fun _ _ => G.cap _)
    have := G.cap j
    have := G.nn_n i
    have := G.nn_n k
    have := nn G.T
    omega

end Double
end Deletion.Frame

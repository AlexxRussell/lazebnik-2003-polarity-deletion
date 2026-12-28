module

public import PolarDeletion.Demand

@[expose] public section

namespace Deletion.Frame
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Frame V)

/-- An equality case of the incidence comparison at order 20. -/
theorem allones_bad (hq : G.q = 4) (hu : num G.U = 4) (hp : num G.P = 10) : False := by
  have he : ∀ i ∈ G.P, G.s i = 1 := by
    intro i hi
    have hs := sum_lb (D := G.P) (f := G.s) (a := 1) (fun _ hx => G.lo1 hx) hi
    rw [G.sumP,hq,hu,hp] at hs
    have := G.lo1 hi
    omega
  have hi : num G.U*5 ≤ G.eU := by
    apply const_le_sum
    intro y hy
    have hay : G.a y = G.n y := by
      unfold a n
      rw [← nsum]
      exact sum_congr rfl fun _ hx => he _ (G.inY.mp hx).2
    have hr := G.row y
    rw [G.high.mp hy,G.asu_signed,hay,hq] at hr
    linarith only [hr,G.tnn y,nn (G.N y ∩ G.U)]
  have hc := G.eU_cap
  rw [hp,hu] at hc
  rw [hu] at hi
  omega

theorem high_zero : num G.U = 0 := by
  have hq := G.two
  have huc := G.high_count
  have hp := G.capP
  have hd := G.demand
  have he := G.eU_add
  have hx := G.eU_cap
  have hh := nn G.U
  rcases par_range G.q with h|h
  · have heven : Even G.q := by
      unfold parity at h
      split at h <;> first | assumption | contradiction
    rw [h,G.no_good_even heven] at hd
    by_contra hb
    have hm := G.good_le_internal (by omega)
    have h3 : 2 ≤ num G.U := by rw [G.no_good_even heven] at hm; omega
    have h2 : G.q ≠ 2 := by
      intro hq2
      have hsig := G.signed_bound
      rw [hq2] at hsig
      norm_num at hsig
      omega
    have h4 : 4 ≤ G.q := by obtain ⟨k,hk⟩ := heven; omega
    have huq : 0 ≤ (num G.U-2)*(G.q-num G.U) := mul_nonneg (by omega) (by omega)
    have hq4 : G.q = 4 := by
      by_contra h5
      have hf : 0 ≤ (G.q-5)*(num G.U-2) := mul_nonneg (by omega) (by omega)
      linarith only [hd,he,hx,hp,huq,hf]
    rw [hq4] at he hp huc huq
    have hu4 : num G.U = 4 := by linarith only [hd,he,hx,hp,huq,huc]
    rw [hu4] at hd he hx hp
    exact G.allones_bad hq4 hu4 (by linarith only [hd,he,hx,hp])
  · rw [h] at hd
    by_contra hb
    have hm := G.good_le_internal (by omega)
    have h3 : 2 ≤ num G.U := by omega
    have h1 := G.cutoff_good h3
    have huq : 0 ≤ (num G.U-2)*(G.q-num G.U) := mul_nonneg (by omega) (by omega)
    have hq3 : 3 ≤ G.q := by
      by_contra! hh2
      have he2 : Even G.q := ⟨1,by omega⟩
      simp [parity,he2] at h
    have hpq : 0 ≤ (G.q-3)*(num G.U-2) := mul_nonneg (by omega) (by omega)
    linarith only [hd,he,hx,hp,huq,hpq,h3,hq,h1]

theorem cap (x : V) : 0 ≤ G.s x := by
  by_contra! h
  have hm : x ∈ G.U := G.high.mpr (by have := G.lower x; omega)
  have := pos hm
  rw [G.high_zero] at this
  omega

theorem odd : ¬ Even G.q := by
  intro h
  have hd := G.demand
  have hi : 0 ≤ G.internal := sum_nonneg fun _ _ => nn _
  rw [G.high_zero, G.no_good_even h] at hd
  simp only [mul_zero] at hd
  omega

end Deletion.Frame

module

public import PolarDeletion.Split

@[expose] public section

namespace Deletion.Frame
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Frame V)

/-- Total missed pairs are nonnegative, including at order six. -/
theorem signed_bound :
    2*G.q-2 + 2*num G.U ≤ (2*G.q+1)*(2*G.q-2)-G.q*(G.q+1) := by
  have hsum : (∑ x, G.asu x) = (G.q+1)*(2*G.q-2)-∑ x, G.s x ^ 2 := by
    unfold asu
    rw [G.swap_full]
    simp only [inter_univ, G.degree, sub_mul, ← sq, sum_sub_distrib, ← mul_sum, G.total]
  have hm : 0 ≤ ∑ x, G.t x := sum_nonneg (fun x _ => G.tnn x)
  simp only [G.row, sum_sub_distrib, sum_add_distrib, ← mul_sum, G.total, nsum, G.size,hsum] at hm
  have he : 2*num G.U ≤ ∑ x, (G.s x ^ 2 - G.s x) := by
    rw [mul_comm,← nconst]
    refine le_trans ?_ (total_ge (subset_univ G.U) _ (fun i _ => ?_))
    · apply sum_le_sum
      intro i hi
      rw [G.high.mp hi]
      norm_num
    · nlinarith only [pair_nn (G.s i)]
  rw [sum_sub_distrib, G.total] at he
  linarith only [hm,he]

theorem variance :
    ((G.q+1)*num G.W+num G.U)^2 ≤ G.q*(G.q+1)*
      (G.q*num G.W+(num G.W)^2+num G.U) := by
  let f := fun x => num (G.N x ∩ G.W)
  have hs : ∑ v, f v = (G.q+1)*num G.W + num G.U := by
    dsimp only [f]
    rw [G.swap_all_num]
    simp only [G.degree,sum_sub_distrib,nconst]
    rw [G.splitW G.s,G.sumZ,G.sumU]
    ring
  have hsq : ∑ v, f v ^ 2 ≤ G.q*num G.W+(num G.W)^2+num G.U := by
    have h := G.pairs univ G.W
    change (∑ x, f x*(f x-1)) ≤ _ at h
    simp only [mul_sub, mul_one, ← sq, sum_sub_distrib, hs] at h
    linarith only [h]
  have hv := squares univ f
  rw [hs,G.size] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left hsq (by rw [← G.size]; exact nn _))

private theorem cap_algebra {q w p k : ℤ} (hq : 3 ≤ q) (hk : 0 < k)
    (hkw : k ≤ w) (hw : p+w=q*(q+1)) (hp : p ≤ 2*q-2+k)
    (hv : ((q+1)*w+k)^2 ≤ q*(q+1)*(q*w+w^2+k)) : k ≤ q := by
  have h3 : q*(q+1) ≤ 3*w := by nlinarith only [hkw,hw,hp,sq_nonneg (q-3),hq]
  have hv' : 0 ≤ w*((q+1)*p-q*(q+1)-2*(q+1)*k)+(q*(q+1)-k)*k := by
    have he : w*((q+1)*p-q*(q+1)-2*(q+1)*k)+(q*(q+1)-k)*k =
        q*(q+1)*(q*w+w^2+k)-((q+1)*w+k)^2 := by
      rw [show p=q*(q+1)-w by omega]; ring
    rw [he]; omega
  have hwpos : 0 < w := by omega
  have ht : 0 < w*((q+1)*p-q*(q+1)-2*(q+1)*k+3*k) := by
    linarith only [hv',mul_lt_mul_of_pos_right (show q*(q+1)-k < 3*w by omega) hk]
  have hj : 0 < (q+1)*p-q*(q+1)-2*(q+1)*k+3*k := pos_of_mul_pos_right ht hwpos.le
  by_contra! hb
  have h1 : (q+1)*p ≤ (q+1)*(2*q-2+k) := mul_le_mul_of_nonneg_left hp (by omega)
  have h2 : 0 ≤ (q-2)*(k-q-1) := mul_nonneg (by omega) (by omega)
  linarith only [hj,h1,h2]

theorem high_count : num G.U ≤ G.q := by
  by_cases h2 : G.q = 2
  · have h := G.signed_bound
    rw [h2] at h
    norm_num at h
    omega
  by_cases h0 : 0 < num G.U
  · exact cap_algebra (by have := G.two; omega) h0 (nle G.UW) G.cardP G.capP G.variance
  · have := G.two; omega

end Deletion.Frame

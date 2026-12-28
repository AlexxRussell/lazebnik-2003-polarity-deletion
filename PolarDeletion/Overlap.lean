module

public import PolarDeletion.Double

@[expose] public section

namespace Deletion.Frame
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Frame V)

def overlap (k j : V) := num (G.R k ∩ G.X j)
def gap (k j : V) := num (G.X k \ G.R j)

namespace Double
variable {G} {x i k : V} (d : G.Double x i k)
include d

theorem maximum : ∃ j ∈ G.M x, G.r k ≤ G.s i * G.overlap k j := by
  have hn : (G.M x).Nonempty := nonemp (by
    change 0 < G.t x
    rw [d.tx]; exact G.low.mp (G.OP d.outi))
  obtain ⟨j,hj,hm⟩ := exists_max_image (G.M x) (G.overlap k) hn
  refine ⟨j,hj,?_⟩
  have hu := le_const_sum (D := G.M x) (f := G.overlap k) hm
  rw [show num (G.M x) = G.s i from d.tx] at hu
  refine le_trans ?_ hu
  refine cover_le (F := fun w => G.R k ∩ G.X w) ?_
  intro z hz
  have hk := G.inY.mpr ⟨G.sym (G.inX.mp d.xk).1,G.OP d.outk⟩
  obtain ⟨w,hw,hw'⟩ := G.cover d.full hk hz
  exact ⟨w,hw,mem_inter.mpr ⟨hz,G.inX.mpr ⟨hw',(G.inR.mp hz).2⟩⟩⟩

omit d in
theorem gap_ge {j y : V} (hk : k ∈ G.P) (hy : y ∈ G.X k \ G.R j) :
    G.overlap k j ≤ G.t y := by
  obtain ⟨hky,hny⟩ := mem_sdiff.mp hy
  obtain ⟨h1,h2⟩ := G.inX.mp hky
  have hij : j ∉ G.M y := fun h => hny (G.inR.mpr ⟨G.rev h,h2⟩)
  refine G.cover_bound (x := j)
    (fun _ h => (G.inX.mp (mem_inter.mp h).2).1) hij ?_
  intro z hz
  exact G.cover h2 (G.inY.mpr ⟨G.sym h1,hk⟩) (mem_inter.mp hz).1

theorem gap_count {j : V} (hj : j ∈ G.M x) :
    G.gap k j*(G.overlap k j-1) ≤ G.r k-G.s i-1 := by
  have hsub : G.X k \ G.R j ⊆ (G.X k).erase x := by
    intro y hy
    refine mem_erase.mpr ⟨?_,(mem_sdiff.mp hy).1⟩
    rintro rfl
    exact (mem_sdiff.mp hy).2 (G.inR.mpr ⟨G.rev hj,d.full⟩)
  have hm : G.gap k j*(G.overlap k j-1) ≤
      ∑ y ∈ (G.X k).erase x, (G.t y-G.s k) := by
    refine le_trans ?_ (total_ge hsub (fun y => G.t y-G.s k)
      (fun _ hy => G.outside_weight d.outk (mem_of_mem_erase hy)))
    refine const_le_sum fun y hy => ?_
    rw [d.unit]
    have := gap_ge (G.OP d.outk) hy
    omega
  have hl := G.weighted (G.OP d.outk)
  rw [← sum_erase_add _ _ d.xk,d.tx,u,d.unit] at hl
  simp only [d.unit] at hm
  linarith only [hm,hl]

theorem max_bounds {j : V} (hj : j ∈ G.M x) (hm : G.r k ≤ G.s i * G.overlap k j) :
    2 ≤ G.overlap k j ∧ G.gap k j ≤ G.q-G.s i-3 ∧ 2*G.gap k j+G.s j ≤ G.q-3 := by
  have h1 := G.lo1 (G.OP d.outi)
  have h2 := d.kmin
  have h3 := d.gap_count hj
  have ht : 2 ≤ G.overlap k j := by
    by_contra! h
    have hb := mul_le_mul_of_nonneg_left (show G.overlap k j ≤ 1 by omega) (show 0 ≤ G.s i by omega)
    linarith only [hm,h2,hb]
  have hd : G.gap k j ≤ G.s i-1 := by
    by_contra! h
    have h4 : G.s i ≤ G.gap k j := by omega
    have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ G.overlap k j-1 by omega)
    linarith only [h3,h5,hm]
  have hn : 0 ≤ G.gap k j := nn _
  have hh : G.gap k j ≤ G.r k-G.s i-1 :=
    le_trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ G.overlap k j-1 by omega) hn) h3
  exact ⟨ht,by linarith only [hh,d.sum_cap,d.imin],
    by linarith only [hh,hd,d.sum_sharp hj,d.imin]⟩

omit d in
theorem witnessI {j z : V} (hz : z ∈ (G.R i \ G.R k) ∩ G.X j) :
    G.q-G.b k-G.gap k j ≤ G.t z := by
  obtain ⟨h1,h2⟩ := mem_inter.mp hz
  have hzf := (G.inX.mp h2).2
  have hn : k ∉ G.M z :=
    fun h => (mem_sdiff.mp h1).2 (G.inR.mpr ⟨G.rev h,hzf⟩)
  have he : G.q-G.b k-G.gap k j = num (G.X k ∩ G.R j) := by
    have h := part_num (G.X k) (G.R j)
    rw [G.sizeX] at h
    unfold gap; omega
  rw [he]
  refine G.cover_bound' (fun _ h => (G.inX.mp (mem_inter.mp h).1).1) hn ?_
  intro y hy
  obtain ⟨hyj,hyz⟩ := G.inR.mp (mem_inter.mp hy).2
  rw [G.ff hzf hyz]
  exact one_le_inter (G.sym (G.inX.mp h2).1) (G.rev hyj)

end Double
end Deletion.Frame

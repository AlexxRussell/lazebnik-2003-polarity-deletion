module

public import PolarDeletion.Private

@[expose] public section

namespace Deletion.Frame
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Frame V)

theorem raw {i : V} (hi : i ∈ G.P) :
    G.r i = G.q*G.s i-num G.P + (∑ j ∈ G.Y i, G.b j) +
      ∑ z ∈ G.X i, (G.n z-1) := by
  have hb := G.Bcount i G.P
  rw [G.Bsum,b1 hi,G.swap_num] at hb
  have he : (∑ y ∈ G.N i, num (G.N y ∩ G.P)) =
      (∑ y ∈ G.Y i, G.n y) + ∑ y ∈ G.X i, G.n y := (G.split_sum _ _).symm
  rw [he] at hb
  have h := G.part (G.M i)
  change num (G.M i ∩ G.P) + G.r i = G.t i at h
  rw [G.t_formula] at h
  rw [sum_sub_distrib, nsum, G.sizeX]
  have eb : ∑ j ∈ G.Y i, G.b j = G.a i-G.n i+∑ j ∈ G.Y i, G.n j := by
    simp only [b,u,sum_add_distrib,sum_sub_distrib,nsum,a,n]
  rw [eb]
  unfold b u
  linarith only [h,hb]

theorem other_disj (i : V) (z : V) (hz : z ∈ G.X i) (w : V) (hw : w ∈ G.X i)
    (hne : z ≠ w) (k : V) (hk : k ∈ (G.Y z).erase i) : k ∉ (G.Y w).erase i := by
  intro hl
  have hki := (mem_erase.mp hk).1
  exact hne (G.c4 hki (G.sym (G.inY.mp (mem_of_mem_erase hk)).1) (G.inX.mp hz).1
    (G.sym (G.inY.mp (mem_of_mem_erase hl)).1) (G.inX.mp hw).1)

theorem other_in (i : V) (z : V) (_hz : z ∈ G.X i) : (G.Y z).erase i ⊆ G.P.erase i :=
  fun _ hk => mem_erase.mpr ⟨(mem_erase.mp hk).1,(G.inY.mp (mem_of_mem_erase hk)).2⟩

theorem other_weight {i : V} (hi : i ∈ G.P) :
    (∑ z ∈ G.X i, (G.t z - G.u i)) ≤ 2*G.q-2-G.s i := by
  have hh := disj_bound (G.other_disj i) (G.other_in i) G.s (fun j _ => G.cap j)
  have hs := sum_erase_add G.P G.s hi
  rw [G.sP] at hs
  rw [sum_congr (s₁ := G.X i) (f := fun z => G.t z - G.u i)
    (g := fun z => ∑ k ∈ (G.Y z).erase i, G.s k) rfl fun z hz => G.Xminus hi hz]
  linarith only [hh,hs]

theorem weighted {i : V} (hi : i ∈ G.P) : G.q*G.u i+2+
    (∑ z ∈ G.X i, (G.t z-G.s i)) ≤ G.r i := by
  have hb : G.n i ≤ ∑ j ∈ G.Y i, G.b j := by
    unfold n
    rw [← nsum]
    apply sum_le_sum
    intro j hj
    obtain ⟨h1,h2⟩ := G.inY.mp hj
    have hl : 1 ≤ G.n j := pos (G.inY.mpr ⟨G.sym h1,hi⟩)
    unfold b; have := G.un h2; omega
  have hu := disj_bound (G.other_disj i) (G.other_in i) G.u
    (fun j hj => G.un (mem_of_mem_erase hj))
  have ha := sum_erase_add G.P G.u hi
  change _ + G.u i = G.α at ha
  have he : (∑ z ∈ G.X i, (G.t z-G.s i)) =
      (∑ z ∈ G.X i, (G.n z-1)) - num (G.X i) +
      (∑ z ∈ G.X i, ∑ k ∈ (G.Y z).erase i, G.u k) := by
    rw [← nsum (G.X i), ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨h1,h2⟩ := G.inX.mp hz
    have hm : i ∈ G.Y z := G.inY.mpr ⟨G.sym h1,hi⟩
    rw [G.tZ h2,G.sum_a,← sum_erase_add _ G.u hm,show G.u i = G.s i-1 by rfl]
    ring
  rw [G.raw hi, G.nP,he,G.sizeX, b]
  rw [show G.u i = G.s i-1 from rfl] at ha ⊢
  linarith only [hb,hu,ha]

theorem outside_weight {i : V} (hi : i ∈ G.O) {y : V} (hy : y ∈ G.X i) :
    0 ≤ G.t y-G.s i := by
  obtain ⟨h1,h2⟩ := G.inX.mp hy
  have hm := G.inY.mpr ⟨G.sym h1,G.OP hi⟩
  have hne : ((G.Y y).erase i).Nonempty := by
    by_contra! hem
    have he : G.Y y = {i} := by rw [← insert_erase hm, hem]; rfl
    exact G.out hi (G.inC.mpr ⟨y,h2,he⟩)
  obtain ⟨k,hk⟩ := hne
  have hs := total_ge (singleton_subset_iff.mpr hk) G.s (fun j _ => G.cap j)
  rw [sum_singleton] at hs
  have hl := G.lo1 (G.inY.mp (mem_of_mem_erase hk)).2
  have h := G.Xminus (G.OP hi) hy
  unfold u at h
  omega

theorem outside_bound {i : V} (hi : i ∈ G.O) {y : V} (hy : y ∈ G.X i) :
    G.q*G.u i+2+(G.t y-G.s i) ≤ G.r i := by
  have h := sum_lb (a := 0) (f := fun z => G.t z-G.s i) (fun _ hz => G.outside_weight hi hz) hy
  rw [mul_zero, zero_add, sub_zero] at h
  exact le_trans (add_le_add_right h _) (G.weighted (G.OP hi))

end Deletion.Frame

module

public import PolarDeletion.Layers

@[expose] public section

namespace Deletion.Frame
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Frame V)

def priv (x i : V) : Prop := x ∈ G.Z ∧ G.Y x = {i}
noncomputable def C : Finset V := by
  classical
  exact G.P.filter fun i => ∃ x, G.priv x i
noncomputable def T : Finset V := G.C.filter fun i => G.u i = 0
noncomputable def F : Finset V := G.C \ G.T
noncomputable def O : Finset V := G.P \ G.C
def g (x : V) := num (G.N x ∩ G.good)
def excess (x : V) : ℤ := max (G.t x-1) 0

theorem priv_mem {x i : V} (h : G.priv x i) : i ∈ G.Y x := by
  rw [h.2]; exact mem_singleton_self _
theorem priv_low {x i : V} (h : G.priv x i) : i ∈ G.P := (G.inY.mp (G.priv_mem h)).2
theorem priv_X {x i : V} (h : G.priv x i) : x ∈ G.X i :=
  G.inX.mpr ⟨G.sym (G.inY.mp (G.priv_mem h)).1,h.1⟩
theorem priv_n {x i : V} (h : G.priv x i) : G.n x = 1 := by rw [n,h.2,num_single]
theorem priv_t {x i : V} (h : G.priv x i) : G.t x = G.u i := by
  rw [G.tZ h.1,a,h.2,sum_singleton,u]

theorem inC {i : V} : i ∈ G.C ↔ ∃ x, G.priv x i := by
  classical
  unfold C
  rw [mem_filter]
  exact and_iff_right_of_imp (by rintro ⟨x,hx⟩; exact G.priv_low hx)
theorem CP : G.C ⊆ G.P := by
  intro i hi
  obtain ⟨_,h⟩ := G.inC.mp hi
  exact G.priv_low h
theorem inT {i : V} : i ∈ G.T ↔ i ∈ G.C ∧ G.u i = 0 := mem_filter
theorem TC : G.T ⊆ G.C := fun _ hi => (G.inT.mp hi).1
theorem TP : G.T ⊆ G.P := Subset.trans G.TC G.CP
theorem OP : G.O ⊆ G.P := sdiff_subset
theorem out {i : V} (hi : i ∈ G.O) : i ∉ G.C := (mem_sdiff.mp hi).2
theorem Tweight {i : V} (hi : i ∈ G.T) : G.s i = 1 := by
  have hu := (G.inT.mp hi).2; unfold u at hu; omega

theorem one_priv {x : V} (hx : x ∈ G.Z) (hn : G.n x = 1) :
    ∃ i, G.priv x i := by
  have hs : (G.Y x).card = 1 := by unfold n num at hn; omega
  obtain ⟨i,hi⟩ := card_eq_one.mp hs
  exact ⟨i,hx,hi⟩

theorem good_T {x : V} (hx : x ∈ G.good) : ∃ i ∈ G.T, G.priv x i := by
  obtain ⟨h1,h2⟩ := G.good_iff.mp hx
  have hn := G.full_sees h1
  have ht := G.tZ h1
  have ha := G.na x
  obtain ⟨i,hi⟩ := G.one_priv h1 (by omega)
  exact ⟨i,G.inT.mpr ⟨G.inC.mpr ⟨x,hi⟩,(G.priv_t hi).symm.trans h2⟩,hi⟩

theorem g_le {x : V} (hx : x ∈ G.Z) : G.g x ≤ num G.T := by
  refine (cover_le (I := G.T) (F := fun i => G.N i ∩ G.N x) ?_).trans ?_
  · intro z hz
    obtain ⟨h1,h2⟩ := mem_inter.mp hz
    obtain ⟨i,hi,hz⟩ := G.good_T h2
    exact ⟨i,hi,mem_inter.mpr ⟨(G.inX.mp (G.priv_X hz)).1,h1⟩⟩
  · rw [← nsum G.T]
    exact sum_le_sum fun i hi => G.thin (by rintro rfl; exact G.nz (G.TP hi) hx)

theorem g_clear {x : V} (hg : 0 < G.g x) : G.R x = ∅ := by
  obtain ⟨z,hz⟩ := nonemp hg
  obtain ⟨h1,h2⟩ := mem_inter.mp hz
  obtain ⟨h3,h4⟩ := G.good_iff.mp h2
  apply eq_empty_of_forall_notMem
  intro y hy
  obtain ⟨h5,h6⟩ := G.inR.mp hy
  have h := one_le_inter (G.sym h1) (G.rev h5)
  rw [← G.ff h3 h6, empty_of_zero (show num (G.M z) = 0 from h4), inter_empty,num_empty] at h
  omega

theorem square_weight (x : V) (hx : x ∈ G.Z) :
    (∑ v ∈ G.N x, G.a v) = 2*G.q-2 - ∑ j ∈ G.M x ∩ G.P, G.s j := by
  have h := G.swap_full (G.N x) G.s
  simp only [show ∀ y, (∑ v ∈ G.N y, G.s v) = G.a y from G.asu_eq] at h
  rw [h, G.splitP, G.WZ]
  have hz : (∑ y ∈ G.Z, num (G.N y ∩ G.N x) * G.s y) = 0 :=
    sum_eq_zero fun _ hy => by rw [G.full.mp hy,mul_zero]
  rw [hz, add_zero, inter_comm (G.M x), ← bit_weight, ← G.sP, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hn : x ≠ j := by rintro rfl; exact G.nz hj hx
  have h1 := G.Bdef x j
  rw [ite_eq_right hn, G.Boff hn, inter_comm,add_zero] at h1
  rw [h1]
  ring

theorem g_identity {x : V} (hx : x ∈ G.Z) :
    G.g x = 4-2*G.n x + (∑ i ∈ G.Y x, G.a i) + (∑ j ∈ G.M x ∩ G.P, G.s j)
      + ∑ y ∈ G.X x, G.excess y := by
  have ha : (∑ y ∈ G.X x, G.a y) =
      num (G.X x)*2+(∑ y ∈ G.X x, G.excess y)-G.g x := by
    have he : G.X x ∩ G.good = G.N x ∩ G.good := by
      ext y; simp only [X,mem_inter,G.good_iff]; tauto
    rw [g,← he,← bit_sum,← nconst,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun y hy => ?_
    have h1 := (G.inX.mp hy).2
    have h2 := G.tZ h1
    have h3 := G.tnn y
    unfold excess
    by_cases h4 : y ∈ G.good
    · rw [b1 h4]; have := (G.good_iff.mp h4).2; omega
    · rw [b0 h4]
      have : G.t y ≠ 0 := fun h => h4 (G.good_iff.mpr ⟨h1,h⟩)
      omega
  have h := G.square_weight x hx
  rw [← G.split_sum, show G.N x ∩ G.Z = G.X x from rfl, ha] at h
  have hc := G.part (G.N x)
  rw [G.card_degZ hx] at hc
  unfold n Y X at *
  linarith only [h,hc]

theorem g_lb {x : V} (hx : x ∈ G.Z) :
    4-2*G.n x + (∑ i ∈ G.Y x, G.a i) + (∑ j ∈ G.M x ∩ G.P, G.s j) ≤ G.g x := by
  rw [G.g_identity hx]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => le_max_right _ _)

theorem priv_misses {x i : V} (h : G.priv x i) : G.M x ⊆ G.P := by
  have hh := G.g_lb h.1
  rw [G.priv_n h,h.2,sum_singleton] at hh
  have ha : 0 ≤ ∑ j ∈ G.M x ∩ G.P, G.s j := sum_nonneg fun _ _ => G.cap _
  have hg : 0 < G.g x := by linarith only [hh,ha,G.nn_a i]
  intro y hy
  by_contra hn
  have hz : y ∈ G.Z := G.full.mpr (by rw [G.low] at hn; have := G.cap y; omega)
  have hm := G.inR.mpr ⟨hy,hz⟩
  rw [G.g_clear hg] at hm
  exact notMem_empty _ hm

end Deletion.Frame

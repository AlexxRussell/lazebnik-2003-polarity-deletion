module

public import PolarDeletion.ExcessBound

@[expose] public section

/-! A full row with two low neighbours, one of weight one. -/
namespace Deletion.Frame
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Frame V)

structure Double (x i k : V) : Prop where
  full : x ∈ G.Z
  outi : i ∈ G.O
  outk : k ∈ G.O
  distinct : i ≠ k
  pair : G.Y x = {i,k}
  unit : G.s k = 1

namespace Double
variable {G} {x i k : V} (d : G.Double x i k)
include d

theorem numx : G.n x = 2 := by simp [n,d.pair,num,d.distinct]

theorem tx : G.t x = G.s i := by
  rw [G.tZ d.full, a, d.pair,sum_insert (by simp [d.distinct]),sum_singleton,d.unit]
  ring

theorem xi : x ∈ G.X i := by
  have he : i ∈ G.Y x := by simp [d.pair]
  exact G.inX.mpr ⟨G.sym (G.inY.mp he).1,d.full⟩

theorem xk : x ∈ G.X k := by
  have he : k ∈ G.Y x := by simp [d.pair]
  exact G.inX.mpr ⟨G.sym (G.inY.mp he).1,d.full⟩

theorem cover2 {z : V} (hz : z ∈ G.Z) :
    bit (G.R i) z + bit (G.R k) z ≤ num (G.N z ∩ G.M x) := by
  have hh (w : V) : bit (G.R w) z = bit (G.M z) w := by
    have he : z ∈ G.R w ↔ w ∈ G.M z :=
      ⟨fun h => G.rev (G.inR.mp h).1,fun h => G.inR.mpr ⟨G.rev h,hz⟩⟩
    simp only [bit,he]
  rw [G.ff d.full hz, ← bit_sum,hh i,hh k]
  exact twoTerms (G.sym (G.inX.mp d.xi).1) (G.sym (G.inX.mp d.xk).1) d.distinct
    (bit (G.M z)) (fun _ _ => (bit_bounds _ _).1)

theorem pair_sum : G.r i + G.r k ≤ ∑ j ∈ G.M x, num (G.X j) := by
  have h := sum_le_sum (s := G.Z)
    (f := fun z => bit (G.R i) z + bit (G.R k) z)
    (g := fun z => num (G.N z ∩ G.M x)) (fun z hz => d.cover2 hz)
  rw [sum_add_distrib,bit_sum,bit_sum,inter_eq_right.mpr (show G.R i ⊆ G.Z from inter_subset_right),
    inter_eq_right.mpr (show G.R k ⊆ G.Z from inter_subset_right),G.swap_num] at h
  exact h

theorem sum_cap : G.r i + G.r k ≤ G.q * G.s i := by
  have h := le_const_sum (D := G.M x) (f := fun j => num (G.X j)) (a := G.q)
    (fun j _ => G.xcap j)
  change _ ≤ G.t x * _ at h
  rw [d.tx,mul_comm] at h
  exact d.pair_sum.trans h

theorem sum_sharp {j : V} (hj : j ∈ G.M x) :
    G.r i + G.r k ≤ G.q * G.s i - (G.s j-1) := by
  have hl := le_const_sum (D := (G.M x).erase j) (f := fun y => num (G.X y)) (a := G.q)
    (fun y _ => G.xcap y)
  have hc := remove_one (G.M x) j
  rw [b1 hj,show num (G.M x) = G.s i from d.tx] at hc
  have h := d.pair_sum
  rw [← sum_erase_add _ _ hj, G.sizeX, b, u] at h
  rw [show num ((G.M x).erase j)=G.s i-1 by omega] at hl
  linarith only [h,hl,G.nn_n j]

theorem kmin : G.s i+1 ≤ G.r k := by
  have h := G.outside_bound d.outk d.xk
  rw [d.tx,u,d.unit] at h
  linarith only [h]

theorem imin : G.q*(G.s i-1)+2 ≤ G.r i := by
  have h := G.outside_bound d.outi d.xi
  rw [d.tx,u] at h
  linarith only [h]

theorem prop (y : V) (hy : y ∈ G.X i) : G.M x ⊆ G.M y := by
  obtain ⟨ha,hb⟩ := G.inX.mp hy
  have hl := G.outside_bound d.outi hy
  rw [u] at hl
  have he : num (G.M x) = G.s i := d.tx
  refine G.force hb (G.inY.mpr ⟨G.sym ha,G.OP d.outi⟩)
    (fun _ hz => G.cover d.full (G.inY.mpr ⟨G.sym (G.inX.mp d.xi).1,G.OP d.outi⟩) hz) ?_ ?_
  · rw [he]
    exact hl
  · linarith only [hl,d.sum_cap,d.kmin]

theorem witnessK {z : V} (hz : z ∈ G.R k) :
    G.q-G.b i ≤ G.t z := by
  have hzf := (G.inR.mp hz).2
  rw [← G.sizeX]
  apply G.small_cover inter_subset_left
  intro y hy
  rw [G.ff hzf (G.inX.mp hy).2]
  have hb : bit (G.M z) i = bit (G.R i) z := by
    have he : i ∈ G.M z ↔ z ∈ G.R i :=
      ⟨fun h' => G.inR.mpr ⟨G.rev h',hzf⟩,fun h' => G.rev (G.inR.mp h').1⟩
    simp only [bit,he]
  rw [hb]
  have hh := d.cover2 hzf
  rw [b1 hz,add_comm] at hh
  exact hh.trans (nle (inter_subset_inter (Subset.refl _) (d.prop y hy)))

theorem exclusive {j : V} (hj : j ∈ G.M x) :
    2 ≤ num ((G.R i \ G.R k) ∩ G.X j) := by
  let D := (G.R i \ G.R k) ∩ G.X j
  have hs : D ⊆ G.R i := fun _ h => (mem_sdiff.mp (mem_inter.mp h).1).1
  have hc : num (G.R i \ D) ≤ ∑ w ∈ (G.M x).erase j, num (G.X w) := by
    apply cover_le
    intro z hz
    obtain ⟨hzi,hout⟩ := mem_sdiff.mp hz
    have hzf := (G.inR.mp hzi).2
    have h := d.cover2 hzf
    rw [b1 hzi] at h
    have he : num (G.N z ∩ (G.M x).erase j) > 0 := by
      have hh := remove_one (G.N z ∩ G.M x) j
      rw [show G.N z ∩ (G.M x).erase j = (G.N z ∩ G.M x).erase j by
        ext; simp only [mem_inter,mem_erase]; tauto]
      by_cases hr : z ∈ G.R k
      · rw [b1 hr] at h
        have := bit_bounds (G.N z ∩ G.M x) j
        omega
      · have hjn : j ∉ G.N z ∩ G.M x := fun h' => hout (mem_inter.mpr
          ⟨mem_sdiff.mpr ⟨hzi,hr⟩,G.inX.mpr ⟨G.sym (mem_inter.mp h').1,hzf⟩⟩)
        rw [b0 hjn] at hh
        rw [b0 hr] at h
        omega
    obtain ⟨w,hw⟩ := nonemp he
    exact ⟨w,(mem_inter.mp hw).2,G.inX.mpr ⟨G.sym (mem_inter.mp hw).1,hzf⟩⟩
  have hu := hc.trans (le_const_sum (a := G.q) (fun y _ => G.xcap y))
  have hn := remove_one (G.M x) j
  rw [b1 hj,show num (G.M x) = G.s i from d.tx] at hn
  rw [show num ((G.M x).erase j) = G.s i-1 by omega] at hu
  have he := numPart hs
  change 2 ≤ num D
  have hl := d.imin
  unfold r at hl
  linarith only [hu,he,hl]

end Double
end Deletion.Frame

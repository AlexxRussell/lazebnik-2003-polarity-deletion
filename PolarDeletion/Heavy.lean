module

public import PolarDeletion.Four

@[expose] public section

namespace Deletion.Frame
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Frame V)

noncomputable def Z0 := G.Z \ G.C.biUnion G.X
noncomputable def H := G.Z0.filter (fun x => G.n x = 2)
noncomputable def Big := G.O.filter (fun i => 1 ≤ G.u i)
noncomputable def f (i : V) := num (G.M i ∩ G.T)
noncomputable def h := G.q - num G.C

theorem Z0full {x : V} (hx : x ∈ G.Z0) : x ∈ G.Z := (mem_sdiff.mp hx).1
theorem Z0out {x i : V} (hx : x ∈ G.Z0) (hi : i ∈ G.Y x) : i ∈ G.O := by
  obtain ⟨h1,h2⟩ := G.inY.mp hi
  refine mem_sdiff.mpr ⟨h2,fun h => (mem_sdiff.mp hx).2 ?_⟩
  exact mem_biUnion.mpr ⟨i,h,G.inX.mpr ⟨G.sym h1,G.Z0full hx⟩⟩

theorem Z0n {x : V} (hx : x ∈ G.Z0) : 2 ≤ G.n x := by
  have h := G.full_sees (G.Z0full hx)
  by_contra! h1
  obtain ⟨i,hi⟩ := G.one_priv (G.Z0full hx) (by omega)
  exact G.out (G.Z0out hx (G.priv_mem hi)) (G.inC.mpr ⟨x,hi⟩)

theorem heavy (hsmall : num G.C < G.q) {x : V} (hx : x ∈ G.H) : G.Y x ⊆ G.Big := by
  obtain ⟨hz,hn⟩ := mem_filter.mp hx
  intro k hk
  have hko := G.Z0out hz hk
  refine mem_filter.mpr ⟨hko,?_⟩
  by_contra! hu
  have h1 := G.un (G.OP hko)
  have he : G.s k = 1 := by unfold u at hu h1; omega
  have hc : 1 < (G.Y x).card := by unfold n num at hn; omega
  obtain ⟨i,hi,hne⟩ := exists_mem_ne hc k
  have hd : G.Double x i k := ⟨G.Z0full hz,G.Z0out hz hi,hko,hne,pcard hi hk hne hn,he⟩
  exact hd.final hsmall

theorem big_size : num G.Big ≤ G.AO := by
  have hsub : G.Big ⊆ G.O := filter_subset _ _
  have hh := total_ge hsub G.u (fun _ h => G.un (G.OP h))
  rw [← nsum G.Big]
  exact le_trans (sum_le_sum (fun _ h => (mem_filter.mp h).2)) hh

theorem heavy_deg (hsmall : num G.C < G.q) (i : V) :
    num (G.N i ∩ G.H) ≤ G.AO := by
  refine le_trans ?_ G.big_size
  refine le_trans ?_ (nle (erase_subset i G.Big))
  refine G.cover_bound inter_subset_left (notMem_erase _ _) ?_
  intro x hx
  have hh := (mem_inter.mp hx).2
  have hn : G.n x = 2 := (mem_filter.mp hh).2
  have hc : 1 < (G.Y x).card := by unfold n num at hn; omega
  obtain ⟨k,hk,hne⟩ := exists_mem_ne hc i
  exact ⟨k,mem_erase.mpr ⟨hne,G.heavy hsmall hh hk⟩,G.sym (G.inY.mp hk).1⟩

theorem weight_row {x : V} (hx : x ∈ G.Z0) :
    num G.T ≤ ∑ i ∈ G.Y x, G.f i := by
  have he (i : V) : G.f i = ∑ p ∈ G.T, bit (G.M p) i := by
    unfold f
    rw [inter_comm,← bit_sum]
    apply sum_congr rfl
    intro p _
    simp only [bit, show p ∈ G.M i ↔ i ∈ G.M p from ⟨G.rev,G.rev⟩]
  simp_rw [he]
  rw [sum_comm, ← nsum G.T]
  apply sum_le_sum
  intro p hp
  have hh := G.splitB (G.Z0full hx) (G.TP hp)
  rw [G.Tweight hp,G.Tclear hp,inter_empty,num_empty,add_zero] at hh
  have hb : (∑ v ∈ G.Y x, G.B p v) = ∑ v ∈ G.Y x, bit (G.M p) v := by
    refine sum_congr rfl fun y hy => G.Boff ?_
    rintro rfl
    exact G.out (G.Z0out hx hy) (G.TC hp)
  rw [hb] at hh
  have := nn (G.N p ∩ G.M x)
  omega

theorem fT {p : V} (hp : p ∈ G.T) : num (G.M p ∩ G.O) = G.h + G.a p := by
  have hm : G.M p ⊆ G.P := by
    intro i hi
    by_contra hn
    have hz : i ∈ G.Z := G.full.mpr (by rw [G.low] at hn; have := G.cap i; omega)
    exact G.Tnotmiss hz hp (G.rev hi)
  have he : G.M p ∩ G.C = G.C.erase p := by
    ext i
    rw [mem_inter,mem_erase]
    exact ⟨fun h => ⟨(G.miss.mp h.1).1.symm,h.2⟩,fun h =>
      ⟨G.pencil (G.TC hp) h.2 h.1.symm,h.2⟩⟩
  have ho : G.M p ∩ G.O = G.M p \ G.C := by
    ext i
    simp only [O,mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hm h.1,h.2⟩⟩
  have hv := part_num (G.M p) G.C
  rw [he,← ho, show num (G.M p)=G.t p from rfl, G.t_formula,G.Tweight hp] at hv
  have hw := remove_one G.C p
  rw [b1 (G.TC hp)] at hw
  unfold h
  omega

theorem fsum : (∑ i ∈ G.O, G.f i) ≤ num G.T*G.h+G.L G.T+G.α := by
  have ha := disj_bound (I := G.T) (F := G.Y)
    (fun _ hi _ hk => G.Ydisj _ (G.TC hi) _ (G.TC hk))
    (E := G.P) (fun _ _ => inter_subset_right) G.u (fun _ hi => G.un hi)
  have hs : (∑ i ∈ G.O, G.f i) = ∑ p ∈ G.T, (G.h+G.a p) := by
    calc
      _ = ∑ i ∈ G.O, ∑ p ∈ G.T, bit (G.M i) p := by
        simp_rw [bit_sum,inter_comm G.T]; rfl
      _ = ∑ p ∈ G.T, ∑ i ∈ G.O, bit (G.M p) i := by
        rw [sum_comm]
        refine sum_congr rfl fun p _ => sum_congr rfl fun i _ => ?_
        simp only [bit, show p ∈ G.M i ↔ i ∈ G.M p from ⟨G.rev,G.rev⟩]
      _ = _ := by
        refine sum_congr rfl fun p hp => ?_
        rw [bit_sum,inter_comm,G.fT hp]
  rw [hs]
  simp only [G.sum_a,sum_add_distrib,nconst,L,α]
  linarith only [ha]

theorem charge (hsmall : num G.C < G.q) :
    num G.T * num G.H ≤ G.AO * (num G.T*G.h+G.L G.T+G.α) := by
  have hl := const_le_sum (D := G.H) (a := num G.T) (f := fun x => ∑ i ∈ G.N x ∩ G.O, G.f i)
    (fun x hx => by
      have hz : x ∈ G.Z0 := (mem_filter.mp hx).1
      have he : G.N x ∩ G.O = G.Y x := by
        ext i
        exact ⟨fun h => G.inY.mpr ⟨(mem_inter.mp h).1,G.OP (mem_inter.mp h).2⟩,
          fun h => mem_inter.mpr ⟨(G.inY.mp h).1,G.Z0out hz h⟩⟩
      rw [he]; exact G.weight_row hz)
  rw [G.swap_wt, mul_comm] at hl
  refine hl.trans (le_trans ?_ (mul_le_mul_of_nonneg_left G.fsum G.AOnn))
  rw [mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (G.heavy_deg hsmall i) (nn _)

end Deletion.Frame

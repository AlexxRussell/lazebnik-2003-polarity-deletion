module

public import PolarDeletion.Propagation

@[expose] public section

/-! Excess multiplicity in the covers at private neighbours. -/
namespace Deletion.Frame
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Frame V)

noncomputable def E (i : V) := G.q*G.u i - (∑ j ∈ G.J i, G.b j) - G.r i
noncomputable def costly (i : V) := G.Z.filter (fun z => G.q-G.b i ≤ G.t z)
noncomputable def UC := ∑ i ∈ G.C, G.u i
noncomputable def AO := ∑ i ∈ G.O, G.u i
noncomputable def excessTotal := ∑ i ∈ G.C, G.E i
def L (D : Finset V) := ∑ i ∈ D, G.n i
def budget (D : Finset V) := ∑ i ∈ D, (G.b i-1)

theorem UCnn : 0 ≤ G.UC := sum_nonneg fun _ hi => G.un (G.CP hi)
theorem AOnn : 0 ≤ G.AO := sum_nonneg fun _ hi => G.un (G.OP hi)
theorem UCadd : G.UC + G.AO = G.α := wtPart G.CP G.u

theorem positive_cost {i z : V} (hi : i ∈ G.C) (hz : z ∈ G.Z)
    (h : bit (G.R i) z < num (G.N z ∩ G.J i)) : G.q-G.b i ≤ G.t z := by
  rw [← G.sizeX]
  apply G.small_cover inter_subset_left
  intro y hy
  rw [G.ff hz (G.inX.mp hy).2]
  have hb : bit (G.M z) i = bit (G.R i) z := by
    have he : i ∈ G.M z ↔ z ∈ G.R i :=
      ⟨fun h' => G.inR.mpr ⟨G.rev h',hz⟩,fun h' => G.rev (G.inR.mp h').1⟩
    simp only [bit,he]
  rw [hb]
  refine le_trans ?_ (nle (inter_subset_inter (Subset.refl _) (G.propJ hi hy)))
  omega

theorem Ecount {i : V} (hi : i ∈ G.C) :
    G.E i = ∑ z ∈ G.Z, (num (G.N z ∩ G.J i)-bit (G.R i) z) := by
  rw [sum_sub_distrib, bit_sum, inter_eq_right.mpr (show G.R i ⊆ G.Z from inter_subset_right),
    G.swap_num]
  change G.E i = (∑ j ∈ G.J i, num (G.X j)) - G.r i
  simp only [G.sizeX,sum_sub_distrib,nconst,G.Jsize hi,E]
  ring

theorem Echeap {i : V} (hi : i ∈ G.C) :
    G.E i ≤ ∑ j ∈ G.J i, num (G.N j ∩ G.costly i) := by
  rw [G.Ecount hi, G.swap_num]
  unfold costly
  rw [sum_filter]
  apply sum_le_sum
  intro z hz
  split
  · have := bit_bounds (G.R i) z; omega
  · rename_i hn
    have := mt (G.positive_cost hi hz) hn
    omega

theorem Elimit {i : V} (hi : i ∈ G.C) :
    G.E i ≤ G.q-G.b i-2-∑ j ∈ G.J i, G.b j := by
  obtain ⟨x,hx⟩ := G.inC.mp hi
  have h := G.keep hi (G.priv_X hx)
  rw [G.priv_t hx] at h
  unfold E
  linarith only [h]

theorem Esmall {i : V} (hi : i ∈ G.T) : G.E i = 0 := by
  have hu := (G.inT.mp hi).2
  have hj := G.Jsize (G.TC hi)
  rw [hu] at hj
  rw [E,hu,empty_of_zero hj,r,G.Tclear hi,num_empty,sum_empty]
  ring

theorem expensive_few {i j : V} (hj : j ∈ G.P)
    (hb : 0 ≤ G.b i) (hq : 3*G.b i+1+G.u j ≤ G.q) :
    num (G.N j ∩ G.costly i) ≤ 3+G.u j := by
  have hu := G.un hj
  have hsub : G.N j ∩ G.costly i ⊆ G.X j :=
    inter_subset_inter (Subset.refl _) (filter_subset _ _)
  have hl : num (G.N j ∩ G.costly i)*(G.q-G.b i-G.u j) ≤
      ∑ z ∈ G.N j ∩ G.costly i, (G.t z - G.u j) := by
    apply const_le_sum
    intro z hz
    have := (mem_filter.mp (mem_inter.mp hz).2).2
    omega
  have hm := total_ge hsub (fun z => G.t z - G.u j)
    (fun _ hz => sub_nonneg.mpr (G.tF hj hz))
  have hcap := (hl.trans hm).trans (G.other_weight hj)
  have hv : 0 < G.q-G.b i-G.u j := by omega
  have h1 : 2*G.q-2-G.s j ≤ (3+G.u j)*(G.q-G.b i-G.u j) := by
    have hpos : 0 ≤ G.u j * (G.q-G.b i-G.u j-1) := mul_nonneg hu (by omega)
    linarith only [hpos,hq,show G.u j = G.s j-1 from rfl]
  exact le_of_mul_le_mul_right (hcap.trans h1) hv

theorem no_expensive {i j : V} (hi : i ∈ G.C) (hj : j ∈ G.J i)
    (hc : j ∈ G.C) (hbig : G.u j < G.q-G.b i) :
    num (G.N j ∩ G.costly i) = 0 := by
  have hm := G.Jforced hi hj hc hbig
  have hl := total_ge (singleton_subset_iff.mpr hm) G.b (fun _ ha => G.nn_b (G.JP hc ha))
  rw [sum_singleton] at hl
  have he : G.N j ∩ G.costly i = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨h1,h2⟩ := mem_inter.mp hz
    obtain ⟨h3,h4⟩ := mem_filter.mp h2
    have := G.keep_t hc (G.inX.mpr ⟨h1,h3⟩)
    have := G.nn_n j
    omega
  rw [he,num_empty]

end Deletion.Frame

module

public import PolarDeletion.Extra

@[expose] public section

namespace Deletion.Frame
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Frame V)

theorem FC : G.F ⊆ G.C := sdiff_subset
theorem Fpos {i : V} (hi : i ∈ G.F) : 1 ≤ G.u i := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
  have h : G.u i ≠ 0 := fun h => h2 (G.inT.mpr ⟨h1,h⟩)
  have hu := G.un (G.CP h1)
  omega

theorem Fbound {i : V} (hi : i ∈ G.F) :
    G.E i ≤ 3*G.u i+2*(G.b i-1) + ∑ j ∈ G.J i \ G.C, G.u j := by
  have hc := G.FC hi
  have huh := G.Fpos hi
  have hb := G.bC hc
  by_cases hex : G.E i ≤ 3*G.u i+2*(G.b i-1)
  · have hn : 0 ≤ ∑ j ∈ G.J i \ G.C, G.u j :=
      sum_nonneg fun _ h => G.un (G.JP hc (mem_sdiff.mp h).1)
    omega
  have hcap := G.Elimit hc
  have hq : ∀ j ∈ G.J i, 3*G.b i+1+G.u j ≤ G.q := by
    intro j hj
    have h := total_ge (singleton_subset_iff.mpr hj) G.b (fun _ h => G.nn_b (G.JP hc h))
    rw [sum_singleton] at h
    have h1 : G.u j ≤ G.b j := le_add_of_nonneg_right (G.nn_n j)
    omega
  have he : (∑ j ∈ G.J i ∩ G.C, num (G.N j ∩ G.costly i)) = 0 := by
    apply sum_eq_zero
    intro j hj
    obtain ⟨h,hc'⟩ := mem_inter.mp hj
    exact G.no_expensive hc h hc' (by have := hq j h; omega)
  have h0 := G.Echeap hc
  rw [← part_sum (G.J i) G.C,he,zero_add] at h0
  have h1 : (∑ j ∈ G.J i \ G.C, num (G.N j ∩ G.costly i)) ≤
      ∑ j ∈ G.J i \ G.C, (3+G.u j) := by
    refine sum_le_sum fun j hj => ?_
    have hm := (mem_sdiff.mp hj).1
    exact G.expensive_few (G.JP hc hm) (by omega) (hq j hm)
  rw [sum_add_distrib,nconst] at h1
  have hm := nle (show G.J i \ G.C ⊆ G.J i from sdiff_subset)
  rw [G.Jsize hc] at hm
  omega

theorem TF_num : num G.T + num G.F = num G.C := numPart G.TC
theorem TF_sum (f : V → ℤ) :
    (∑ i ∈ G.T, f i) + (∑ i ∈ G.F, f i) = ∑ i ∈ G.C, f i := wtPart G.TC f

theorem UConF : ∑ i ∈ G.F, G.u i = G.UC := by
  have ht : ∑ i ∈ G.T, G.u i = 0 := sum_eq_zero fun _ hi => (G.inT.mp hi).2
  rw [UC,← G.TF_sum, ht,zero_add]

theorem Fnum : num G.F ≤ G.UC := by
  rw [← G.UConF,← nsum]
  exact sum_le_sum fun _ hi => G.Fpos hi

theorem Ebound : G.excessTotal ≤ 3*G.UC + 2*G.budget G.F + G.AO := by
  have hz : ∑ i ∈ G.T, G.E i = 0 := sum_eq_zero fun _ hi => G.Esmall hi
  have hb : (∑ i ∈ G.F, ∑ j ∈ G.J i \ G.C, G.u j) ≤ G.AO := by
    refine disj_bound (I := G.F) (F := fun i => G.J i \ G.C) (E := G.O) ?_ ?_ G.u
      (fun _ hj => G.un (G.OP hj))
    · intro i hi k hk hn j hj hj'
      exact G.Jdisj i (G.FC hi) k (G.FC hk) hn j (mem_sdiff.mp hj).1 (mem_sdiff.mp hj').1
    · intro i hi j hj
      exact mem_sdiff.mpr ⟨G.JP (G.FC hi) (mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2⟩
  have hl := sum_le_sum (s := G.F) (f := G.E)
    (g := fun i => 3*G.u i+2*(G.b i-1) + ∑ j ∈ G.J i \ G.C, G.u j)
    (fun i hi => G.Fbound hi)
  simp only [sum_add_distrib,← mul_sum,G.UConF] at hl
  rw [excessTotal,← G.TF_sum,hz,zero_add,budget]
  exact hl.trans (add_le_add_right hb _)

end Deletion.Frame

module

public import PolarDeletion.Counts

@[expose] public section

/-! A four-cycle-free graph with one edge above the proposed bound. -/

namespace Deletion
open Finset

structure Frame (V : Type*) [Fintype V] [DecidableEq V] where
  q : ℤ
  two : 2 ≤ q
  N : V → Finset V
  sym : ∀ {x y}, x ∈ N y → y ∈ N x
  loop : ∀ x, x ∉ N x
  thin : ∀ {x y}, x ≠ y → num (N x ∩ N y) ≤ 1
  size : num (univ : Finset V) = q * (q+1)
  mass : ∑ x, (q+1-num (N x)) = 2*q-2

namespace Frame
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Frame V)

def s (x : V) : ℤ := G.q+1-num (G.N x)
def M (x : V) : Finset V := univ.filter fun y => x ≠ y ∧ G.N x ∩ G.N y = ∅
def t (x : V) : ℤ := num (G.M x)
def B (x y : V) : ℤ := bit (G.M x) y + if x = y then G.s x else 0
def asu (x : V) : ℤ := ∑ v ∈ G.N x, G.s v

theorem total : ∑ x, G.s x = 2*G.q-2 := G.mass

theorem degree (x : V) : num (G.N x) = G.q+1-G.s x := by unfold s; omega

theorem size_le (x : V) : num (G.N x) ≤ G.q*(G.q+1)-1 := by
  have := nle (show insert x (G.N x) ⊆ univ from subset_univ _)
  rw [G.size] at this
  rw [show num (insert x (G.N x)) = num (G.N x)+1 by simp [num, G.loop]] at this
  omega

theorem adj {x y : V} : x ∈ G.N y ↔ y ∈ G.N x := ⟨G.sym, G.sym⟩

theorem bit_adj (x y : V) : bit (G.N x) y = bit (G.N y) x := by
  simp only [bit, G.adj (x := y) (y := x)]

theorem adj_ne {x y : V} (h : x ∈ G.N y) : x ≠ y := by
  rintro rfl
  exact G.loop _ h

theorem c4 {x y z w : V} (h : x ≠ y)
    (hxz : z ∈ G.N x) (hyz : z ∈ G.N y) (hxw : w ∈ G.N x) (hyw : w ∈ G.N y) :
    z = w :=
  unique_of_num (G.thin h) (mem_inter.mpr ⟨hxz,hyz⟩) (mem_inter.mpr ⟨hxw,hyw⟩)

@[simp] theorem miss {x y : V} : y ∈ G.M x ↔ x ≠ y ∧ G.N x ∩ G.N y = ∅ := by
  simp only [M, mem_filter, mem_univ, true_and]

theorem rev {x y : V} (h : x ∈ G.M y) : y ∈ G.M x :=
  G.miss.mpr ⟨(G.miss.mp h).1.symm, by rw [inter_comm, (G.miss.mp h).2]⟩

theorem nohit {x y z : V} (h : y ∈ G.M x) (hx : z ∈ G.N x) (hy : z ∈ G.N y) : False := by
  have hm : z ∈ G.N x ∩ G.N y := mem_inter.mpr ⟨hx,hy⟩
  rw [(G.miss.mp h).2] at hm
  exact notMem_empty z hm

theorem miss_of {x y : V} (h : x ≠ y) (hn : ∀ z ∈ G.N x, z ∉ G.N y) :
    y ∈ G.M x := by
  refine G.miss.mpr ⟨h, eq_empty_of_forall_notMem ?_⟩
  intro z hz
  exact hn _ (mem_inter.mp hz).1 (mem_inter.mp hz).2

theorem tnn (x : V) : 0 ≤ G.t x := nn _

theorem Bdef (x y : V) :
    G.B x y = 1 + (if x = y then G.q else 0) - num (G.N x ∩ G.N y) := by
  by_cases he : x = y
  · subst y
    simp [B, bit, s, add_comm]
  · simp only [B, ite_eq_right he]
    by_cases hm : y ∈ G.M x
    · rw [b1 hm, (G.miss.mp hm).2, num_empty]; omega
    · rw [b0 hm]
      have hne : G.N x ∩ G.N y ≠ ∅ := fun h => hm (G.miss.mpr ⟨he,h⟩)
      have h1 := nn (G.N x ∩ G.N y)
      have h2 := G.thin he
      have h3 : num (G.N x ∩ G.N y) ≠ 0 := fun h => hne (empty_of_zero h)
      omega

theorem Bsym (x y : V) : G.B x y = G.B y x := by
  rw [G.Bdef, G.Bdef, inter_comm]
  simp only [eq_comm (a := x) (b := y)]

theorem Boff {x y : V} (hn : x ≠ y) : G.B x y = bit (G.M x) y := by
  simp [B,hn]

theorem Bdiag (x : V) : G.B x x = G.s x := by simp [B,bit]

theorem swap (D E : Finset V) (f : V → V → ℤ) :
    (∑ x ∈ D, ∑ y ∈ G.N x ∩ E, f x y) = ∑ y ∈ E, ∑ x ∈ G.N y ∩ D, f x y := by
  have h (A : Finset V) (x : V) (g : V → ℤ) :
      (∑ y ∈ G.N x ∩ A, g y) = ∑ y ∈ A, bit (G.N x) y * g y := by
    rw [bit_weight, inter_comm]
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [G.bit_adj]

theorem swap_num (D E : Finset V) :
    (∑ x ∈ D, num (G.N x ∩ E)) = ∑ y ∈ E, num (G.N y ∩ D) := by
  simpa only [nsum] using G.swap D E (fun _ _ => 1)

theorem swap_wt (D E : Finset V) (f : V → ℤ) :
    (∑ x ∈ D, ∑ y ∈ G.N x ∩ E, f y) = ∑ y ∈ E, num (G.N y ∩ D) * f y := by
  simpa only [nconst] using G.swap D E (fun _ y => f y)

theorem swap_full (D : Finset V) (f : V → ℤ) :
    (∑ x ∈ D, ∑ y ∈ G.N x, f y) = ∑ y, num (G.N y ∩ D) * f y := by
  simpa only [inter_univ] using G.swap_wt D univ f

theorem swap_all (D : Finset V) (f : V → ℤ) :
    (∑ x, ∑ y ∈ G.N x ∩ D, f y) = ∑ y ∈ D, num (G.N y) * f y := by
  simpa only [inter_univ] using G.swap_wt univ D f

theorem swap_all_num (D : Finset V) :
    (∑ x, num (G.N x ∩ D)) = ∑ y ∈ D, num (G.N y) := by
  simpa only [inter_univ] using G.swap_num univ D

theorem Bsum (x : V) (D : Finset V) :
    (∑ y ∈ D, G.B x y) = num (G.M x ∩ D) + bit D x * G.s x := by
  simp only [B, sum_add_distrib, bit_sum, sum_ite_eq]
  unfold bit
  rw [inter_comm]
  split <;> simp

theorem Bcount (x : V) (D : Finset V) :
    (∑ y ∈ D, G.B x y) =
      num D + bit D x * G.q - ∑ y ∈ D, num (G.N y ∩ G.N x) := by
  simp only [G.Bdef, sum_sub_distrib, sum_add_distrib, nsum, sum_ite_eq, bit]
  simp_rw [inter_comm (G.N x)]
  split <;> simp

theorem row (x : V) : G.t x = G.q*G.s x + G.asu x - 1 := by
  have h := G.Bcount x univ
  rw [G.Bsum, inter_univ, b1 (mem_univ x), G.size, G.swap_all_num] at h
  have hsum : (∑ y ∈ G.N x, num (G.N y)) = num (G.N x)*(G.q+1) - G.asu x := by
    simp only [G.degree, sum_sub_distrib, nconst, asu]
  rw [hsum, G.degree] at h
  unfold t
  linarith only [h]

theorem commute (x y : V) :
    (∑ v ∈ G.N x, G.B y v) = (∑ v ∈ G.N y, G.B x v) + G.s y - G.s x := by
  rw [G.Bcount,G.Bcount,G.swap_num,G.bit_adj,G.degree,G.degree]
  ring

theorem flow (x y : V) :
    num (G.N x ∩ G.M y) + bit (G.N x) y * G.s y =
    num (G.N y ∩ G.M x) + bit (G.N y) x * G.s x + G.s y - G.s x := by
  have h := G.commute x y
  rw [G.Bsum,G.Bsum,inter_comm (G.M y),inter_comm (G.M x)] at h
  exact h

end Frame
end Deletion

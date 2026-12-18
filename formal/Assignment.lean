import TreeCover
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! At most one positive cell per positive row forces a whole-item
assignment, independently of a common multiplicity. Conversely every
such assignment gives a matrix with that support bound at scale one. -/
namespace Regular
open Finset
open scoped Classical
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B]

def cells (x : A → B → ℕ) : ℕ :=
  ∑ a, (univ.filter (fun b => 0 < x a b)).card

def Assignment (w : A → ℕ) (v : B → ℕ) : Prop :=
  ∃ f : A → B, ∀ b, ∑ a ∈ univ.filter (fun a => f a = b), w a = v b

theorem extract {w : A → ℕ} {v : B → ℕ} {t : ℕ} {x : A → B → ℕ}
    (ht : 0 < t) (hw : ∀ a, 0 < w a)
    (hr : ∀ a, rows x a = w a * t) (hc : ∀ b, cols x b = v b * t)
    (hs : cells x ≤ Fintype.card A) : Assignment w v := by
  let support (a : A) := univ.filter (fun b => 0 < x a b)
  have positive (a : A) : 1 ≤ (support a).card := by
    by_contra small
    have empty : support a = ∅ := card_eq_zero.mp (by omega)
    have zero (b : B) : x a b = 0 := by
      by_contra h
      have inside : b ∈ support a := mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero h⟩
      simp [empty] at inside
    have pos := Nat.mul_pos (hw a) ht
    rw [← hr a] at pos
    simp [rows,zero] at pos
  have single (a : A) : ∃ b, support a = {b} := by
    apply card_eq_one.mp
    refine le_antisymm ?_ (positive a)
    by_contra h
    have big : (∑ _ : A, (1 : ℕ)) < ∑ i, (support i).card :=
      sum_lt_sum (fun i _ => positive i) ⟨a,mem_univ _,by omega⟩
    exact hs.not_gt (by simpa [cells,support] using big)
  choose f hf using single
  have off (a : A) (b : B) (ne : f a ≠ b) : x a b = 0 := by
    by_contra h
    have inside : b ∈ support a := mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero h⟩
    rw [hf a,mem_singleton] at inside
    exact ne inside.symm
  have repr (a : A) (b : B) : x a b = if f a = b then w a * t else 0 := by
    split
    next eq =>
      rw [← eq,← hr a,rows,sum_eq_single (f a)]
      · exact fun i _ h => off a i (Ne.symm h)
      simp
    next ne => exact off a b ne
  refine ⟨f,fun b => Nat.eq_of_mul_eq_mul_right ht ?_⟩
  rw [sum_mul,sum_filter,← hc b,cols]
  exact sum_congr rfl fun a _ => (repr a b).symm

theorem realize {w : A → ℕ} {v : B → ℕ} (h : Assignment w v) :
    ∃ x : A → B → ℕ, (∀ a, rows x a = w a * 1) ∧
      (∀ b, cols x b = v b * 1) ∧ cells x ≤ Fintype.card A := by
  obtain ⟨f,hf⟩ := h
  let x (a : A) (b : B) : ℕ := if f a = b then w a else 0
  refine ⟨x,?_,?_,?_⟩
  · intro a
    simp [rows,x]
  · intro b
    rw [mul_one,← hf b,sum_filter]
    rfl
  · have le (a : A) : (univ.filter (fun b => 0 < x a b)).card ≤ 1 := by
      rw [← card_singleton (f a)]
      apply card_le_card
      intro b hb
      by_contra ne
      have off : f a ≠ b := fun eq => ne (mem_singleton.mpr eq.symm)
      have pos := (mem_filter.mp hb).2
      simp [x,off] at pos
    apply le_trans (sum_le_sum (s := univ) (fun a _ => le a))
    simp

#print axioms extract
#print axioms realize
end
end Regular


import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-! Subdivide every edge of a height-two rooted tree. An outer vertex i
joins the middle vertex i to its parent. The parent of a center is the
global root. Each other vertex has its own branch center as parent. -/
namespace Regular
open Finset
open scoped Classical
noncomputable section
variable {I A : Type} [Fintype I]

structure Branch (I A : Type) where
  tag : I → A
  tip : A → I
  section_eq : ∀ a, tag (tip a) = a

namespace Branch
variable (f : Branch I A)

def center (i : I) : Prop := f.tip (f.tag i) = i
def leaves : Finset I := univ.filter (fun i => ¬f.center i)
def kids (i : I) : Finset I := f.leaves.filter (fun x => f.tip (f.tag x) = i)
def weight (a : A) : ℕ := (univ.filter (fun i => f.tag i = a)).card
def up (p : I → ℕ) (i : I) : ℕ := ∑ x ∈ f.kids i, p x
def root (r : A → ℕ) (i : I) : ℕ := if f.center i then r (f.tag i) else 0
def unit (t : ℕ) (i : I) : ℕ := if f.center i then 0 else t

omit [Fintype I] in
theorem at_tip (a : A) : f.center (f.tip a) := by
  unfold center
  rw [f.section_eq]

theorem none {i : I} (h : ¬ f.center i) : f.kids i = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx => h ?_
  rw [← (mem_filter.mp hx).2]
  exact f.at_tip _

theorem count (a : A) : f.weight a = (f.kids (f.tip a)).card + 1 := by
  have inj : Function.Injective f.tip := Function.LeftInverse.injective f.section_eq
  have eq : univ.filter (fun i => f.tag i = a) = insert (f.tip a) (f.kids (f.tip a)) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_insert,kids,leaves,center,inj.eq_iff]
    by_cases hx : f.tag x = a
    · rw [hx]
      by_cases h : x = f.tip a
      · simp [h]
      simp [h]
      exact mem_filter.mpr ⟨mem_univ _,by rw [hx]; exact Ne.symm h⟩
    · have h : x ≠ f.tip a := fun e => hx (e ▸ f.section_eq a)
      simp [h,hx]
  have h : f.tip a ∉ f.kids (f.tip a) := by simp [kids,leaves,at_tip]
  unfold weight
  rw [eq,card_insert_of_notMem h]

theorem pos (a : A) : 0 < f.weight a := by rw [f.count]; omega

theorem unit_up (t : ℕ) (i : I) :
    f.up (f.unit t) i = (f.kids i).card * t := by
  unfold up
  rw [← Nat.nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun x hx => ?_
  exact ite_eq_right (mem_filter.mp (mem_filter.mp hx).1).2

theorem small (i : I) : (f.kids i).card < Fintype.card I := by
  have h : i ∉ f.kids i := by
    by_cases e : f.center i
    · simp [kids,leaves,e]
    rw [f.none e]
    simp
  rw [← card_univ]
  exact card_lt_card ⟨subset_univ _,fun he => h (he (mem_univ i))⟩

/-- Subtract the middle equation from the outer equation. The opposite
tree disappears. This forces the entire marginal on this side. -/
theorem force {t : ℕ} {p : I → ℕ} {r : A → ℕ}
    (off : ∀ i, f.center i → p i = 0)
    (eq : ∀ i, p i + f.root r i = f.up p i + t) :
    p = f.unit t ∧ ∀ a, r a = f.weight a * t := by
  have hp : p = f.unit t := by
    funext i
    by_cases h : f.center i
    · simpa [unit,h] using off i h
    simpa [unit,root,h,up,f.none h] using eq i
  refine ⟨hp,fun a => ?_⟩
  have e := eq (f.tip a)
  rw [off _ (f.at_tip a),zero_add,hp,f.unit_up] at e
  simpa [root,at_tip,f.section_eq,f.count,add_mul] using e

theorem make (t : ℕ) (r : A → ℕ) (hr : ∀ a, r a = f.weight a * t) (i : I) :
    f.unit t i + f.root r i = f.up (f.unit t) i + t := by
  by_cases h : f.center i
  · have e := f.count (f.tag i)
    rw [show f.tip (f.tag i) = i from h] at e
    rw [f.unit_up]
    simp [unit,root,h,hr,e,add_mul]
  simp [unit,root,h,up,f.none h]

#print axioms force
#print axioms make
#print axioms small
end Branch
end
end Regular

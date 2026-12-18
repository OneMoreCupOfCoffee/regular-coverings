import Triples
import HeightTwo
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Pass between multiplicities on the legal path index and four
coordinates. The two leaf coordinates vanish at centers. Counting
their nonzero extensions counts exactly the original support. -/
namespace Regular
open Finset
open scoped Classical
noncomputable section
variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]

def asPaths (T : Trees I A B) (v : T.PathIndex → ℕ) : Paths I A B :=
  ⟨(fun i => v (.inr (.inl i))),
   (fun i => if h : i ∈ T.left.leaves then v (.inr (.inr (.inl ⟨i,h⟩))) else 0),
   (fun i => if h : i ∈ T.right.leaves then v (.inr (.inr (.inr ⟨i,h⟩))) else 0),
   (fun a b => v (.inl (a,b)))⟩

private theorem extend_occ (s : Finset I) (f : ↥s → ℕ) :
    occ (fun i => if h : i ∈ s then f ⟨i,h⟩ else 0) = occ f := by
  symm
  unfold occ
  refine card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,by
      dsimp only
      rw [dite_eq_left i.property]
      exact (mem_filter.mp hi).2⟩
  · intro i _ j _ e
    exact Subtype.ext e
  · intro i hi
    have pos := (mem_filter.mp hi).2
    dsimp only at pos
    split at pos
    next h => exact ⟨⟨i,h⟩,mem_filter.mpr ⟨mem_univ _,pos⟩,rfl⟩
    omega

theorem inject (T : Trees I A B) (v : T.PathIndex → ℕ) :
    let P := asPaths T v
    (∀ i, T.left.center i → P.low i = 0) ∧
    (∀ i, T.right.center i → P.high i = 0) ∧
    support P = (univ.filter fun t => 0 < v t).card := by
  dsimp only [asPaths]
  refine ⟨?_,?_,?_⟩
  · intro i hi
    simp [Branch.leaves,hi]
  · intro i hi
    simp [Branch.leaves,hi]
  rw [support,outside,extend_occ T.left.leaves (fun i => v (.inr (.inr (.inl i)))),
    extend_occ T.right.leaves (fun i => v (.inr (.inr (.inr i))))]
  simp only [occ,cells,card_filter,Fintype.sum_sum_type,Fintype.sum_prod_type]
  ac_rfl

omit [Fintype A] [Fintype B] in
theorem project (T : Trees I A B) (P : Paths I A B)
    (offL : ∀ i, T.left.center i → P.low i = 0)
    (offR : ∀ i, T.right.center i → P.high i = 0) :
    ∃ v : T.PathIndex → ℕ, asPaths T v = P := by
  let v : T.PathIndex → ℕ := Sum.elim (fun p => P.cross p.1 p.2)
    (Sum.elim P.diag (Sum.elim (fun i => P.low i.val) (fun i => P.high i.val)))
  refine ⟨v,?_⟩
  have low : (asPaths T v).low = P.low := by
    funext i
    by_cases h : T.left.center i <;> simp [asPaths,v,Branch.leaves,h,offL]
  have high : (asPaths T v).high = P.high := by
    funext i
    by_cases h : T.right.center i <;> simp [asPaths,v,Branch.leaves,h,offR]
  exact congrArg₂ (fun l r => Paths.mk P.diag l r P.cross) low high

#print axioms inject
#print axioms project
end
end Regular


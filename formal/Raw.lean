import TreeCover

/-!
A uniform positive middle multiplicity forces both outer multiplicities
and the scale. Each tree has a leaf supplied by the other tree's center.
At this leaf the outer-minus-middle difference is nonnegative, and the
branch equations then determine the total at the root.
-/
namespace Regular
open Finset
open scoped Classical
noncomputable section
variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]

def Uniform (T : Trees I A B) (P : Paths I A B) : Prop :=
  ∃ l d u : ℕ, 0 < d ∧ (∀ i, P.bot T i = l) ∧ (∀ i, P.mid T i = d) ∧
    (∑ a, rows P.cross a = d) ∧ (∀ i, P.top T i = u) ∧
    (∀ i, T.left.center i → P.low i = 0) ∧ (∀ i, T.right.center i → P.high i = 0)

private theorem scale_side (f : Branch I A) {l d : ℕ} {p : I → ℕ} {r : A → ℕ}
    {j : I} (leaf : ¬ f.center j) (off : ∀ i, f.center i → p i = 0)
    (root : ∑ a, r a = d) (level : ∀ i, p i + f.root r i + d = f.up p i + l) :
    ∃ t : ℕ, d = Fintype.card I * t ∧ l = (Fintype.card I + 1) * t := by
  have e := level j
  simp [Branch.root,leaf,Branch.up,f.none leaf] at e
  obtain ⟨_,hr⟩ := f.force (t:=l-d) (r:=r) off (fun i => by
    have eq := level i
    omega)
  have step : d = Fintype.card I * (l-d) := by
    calc
      d = ∑ a, r a := root.symm
      _ = ∑ a, f.weight a * (l-d) := sum_congr rfl fun a _ => hr a
      _ = Fintype.card I * (l-d) := by rw [← sum_mul,f.sum]
  refine ⟨l-d,step,?_⟩
  rw [Nat.add_mul,one_mul,← step]
  omega

theorem uniform_iff (T : Trees I A B) (P : Paths I A B) (hm : 0 < Fintype.card I) :
    Uniform T P ↔ ∃ t : ℕ, 0 < t ∧ Balanced T P t := by
  constructor
  · rintro ⟨l,d,u,hd,bot,mid,root,top,left,right⟩
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp hm
    have leafL : ¬ T.left.center (T.right.tip (T.right.tag i)) :=
      fun h => T.disjoint _ h (T.right.at_tip _)
    have leafR : ¬ T.right.center (T.left.tip (T.left.tag i)) :=
      T.disjoint _ (T.left.at_tip _)
    obtain ⟨t,et,el⟩ := scale_side T.left (l:=l) leafL left root (by
      intro j
      have b := bot j
      have m := mid j
      unfold Paths.bot at b
      unfold Paths.mid at m
      omega)
    have other : ∑ b, cols P.cross b = d := by
      unfold cols
      rw [sum_comm]
      exact root
    obtain ⟨s,es,eu⟩ := scale_side T.right (l:=u) leafR right other (by
      intro j
      have a := top j
      have m := mid j
      unfold Paths.top at a
      unfold Paths.mid at m
      omega)
    have eq := Nat.eq_of_mul_eq_mul_left hm (es.symm.trans et)
    subst s
    have ht : 0 < t := Nat.pos_of_ne_zero (fun h => by simp [et,h] at hd)
    exact ⟨t,ht,left,right,fun j => (bot j).trans el,fun j => (mid j).trans et,
      root.trans et,fun j => (top j).trans eu⟩
  rintro ⟨t,ht,h⟩
  exact ⟨_,_,_,Nat.mul_pos hm ht,h.bottom,h.middle,h.root,h.upper,h.zeroL,h.zeroR⟩

#print axioms uniform_iff
end
end Regular


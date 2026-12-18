import Triples
import Raw

/-! Incidences of actual path multiplicities. The four path families are
decoded into legal triples before testing any rank or point. -/
namespace Regular
open Finset
open scoped Classical
noncomputable section
variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]

def mass (T : Trees I A B) (P : Paths I A B) : T.PathIndex → ℕ
  | .inl (a,b) => P.cross a b
  | .inr (.inl i) => P.diag i
  | .inr (.inr (.inl i)) => P.low i.val
  | .inr (.inr (.inr k)) => P.high k.val

def hits (T : Trees I A B) (P : Paths I A B) (g : I × Option I × I → Prop) : ℕ :=
  ∑ p, if g (T.decode p) then mass T P p else 0

theorem hits_parts (T : Trees I A B) (P : Paths I A B) (g : I × Option I × I → Prop) :
    hits T P g =
      (∑ a, ∑ b, if g (T.left.tip a,none,T.right.tip b) then P.cross a b else 0) +
      ((∑ i, if g (i,some i,i) then P.diag i else 0) +
        ((∑ i ∈ T.left.leaves, if g (i,some (T.left.tip (T.left.tag i)),
          T.left.tip (T.left.tag i)) then P.low i else 0) +
         (∑ k ∈ T.right.leaves, if g (T.right.tip (T.right.tag k),
           some (T.right.tip (T.right.tag k)),k) then P.high k else 0))) := by
  simp only [hits,Trees.PathIndex,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Trees.decode,mass]
  rw [← Finset.sum_coe_sort T.left.leaves (fun i => if g (i,some (T.left.tip (T.left.tag i)),
          T.left.tip (T.left.tag i)) then P.low i else 0),
      ← Finset.sum_coe_sort T.right.leaves (fun k => if g (T.right.tip (T.right.tag k),
          some (T.right.tip (T.right.tag k)),k) then P.high k else 0)]
  rfl

omit [Fintype A] in
theorem Branch.leaf_hits (f : Branch I A) (p : I → ℕ)
    (off : ∀ i, f.center i → p i = 0) (i : I) :
    (∑ x ∈ f.leaves, if x = i then p x else 0) = p i := by
  rw [sum_ite_eq']
  by_cases h : f.center i
  · simp [leaves,h,off i h]
  simp [leaves,h]

omit [Fintype A] in
theorem Branch.parent_hits (f : Branch I A) (p : I → ℕ) (i : I) :
    (∑ x ∈ f.leaves, if f.tip (f.tag x) = i then p x else 0) = f.up p i := by
  rw [← sum_filter]
  rfl

omit [Fintype I] in
theorem Branch.tip_hits (f : Branch I A) (p : A → ℕ) (i : I) :
    (∑ a, if f.tip a = i then p a else 0) = f.root p i := by
  by_cases h : f.center i
  · have eq : ∀ a, f.tip a = i ↔ a = f.tag i := by
      intro a
      exact ⟨fun e => (f.section_eq a).symm.trans (congrArg f.tag e),fun e => e.symm ▸ h⟩
    simp [eq,root,h]
  have ne (a : A) : f.tip a ≠ i := fun e => h (e ▸ f.at_tip a)
  simp [ne,root,h]

theorem incidence (T : Trees I A B) (P : Paths I A B)
    (offL : ∀ i, T.left.center i → P.low i = 0)
    (offR : ∀ i, T.right.center i → P.high i = 0) :
    (∀ i, hits T P (fun x => x.1 = i) = P.bot T i) ∧
    (∀ i, hits T P (fun x => x.2.1 = some i) = P.mid T i) ∧
    (hits T P (fun x => x.2.1 = none) = ∑ a, rows P.cross a) ∧
    (∀ i, hits T P (fun x => x.2.2 = i) = P.top T i) := by
  refine ⟨fun i => ?_,fun i => ?_,?_,fun i => ?_⟩
  · rw [hits_parts]
    have root : (∑ a, ∑ b, if T.left.tip a = i then P.cross a b else 0) =
        T.left.root (rows P.cross) i := by
      rw [← T.left.tip_hits]
      exact sum_congr rfl fun a _ => by by_cases h : T.left.tip a = i <;> simp [h,rows]
    rw [root,sum_ite_eq',ite_eq_left (mem_univ _),T.left.leaf_hits _ offL,T.right.parent_hits]
    unfold Paths.bot
    omega
  · rw [hits_parts]
    simp only [reduceCtorEq,ite_false,sum_const_zero,zero_add,Option.some.injEq]
    rw [sum_ite_eq',ite_eq_left (mem_univ _),T.left.parent_hits,T.right.parent_hits]
    unfold Paths.mid
    omega
  · simp [hits_parts,rows]
  · rw [hits_parts]
    have root : (∑ a, ∑ b, if T.right.tip b = i then P.cross a b else 0) =
        T.right.root (cols P.cross) i := by
      rw [sum_comm,← T.right.tip_hits]
      exact sum_congr rfl fun b _ => by by_cases h : T.right.tip b = i <;> simp [h,cols]
    rw [root,sum_ite_eq',ite_eq_left (mem_univ _),T.left.parent_hits,T.right.leaf_hits _ offR]
    unfold Paths.top
    omega

#print axioms hits_parts
#print axioms Branch.leaf_hits
#print axioms Branch.parent_hits
#print axioms Branch.tip_hits
#print axioms incidence
end
end Regular

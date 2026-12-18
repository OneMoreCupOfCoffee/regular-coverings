import TreeCover
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fin.Embedding

/-!
Realize arbitrary strictly positive branch weights. The labels
(a,i), for i < w(a), fill the whole middle level. Permuting the level
places each (a,0) at a prescribed center. The two constructions share
a level and use disjoint sets of centers.
-/
namespace Regular
open Finset
open scoped Classical
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] {m : ℕ}

theorem branch_at (w : A → ℕ) (hw : ∀ a, 0 < w a) (sw : ∑ a, w a = m)
    (c : A ↪ Fin m) : ∃ L : Branch (Fin m) A, L.weight = w ∧ L.tip = c := by
  have size : Fintype.card (Σ a, Fin (w a)) = m := by
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin] using sw
  let base := Fintype.equivFinOfCardEq size
  let center (a : A) := base ⟨a,⟨0,hw a⟩⟩
  have inj : Function.Injective center := by
    intro a b h
    exact congrArg Sigma.fst (base.injective h)
  obtain ⟨π,fixed⟩ := Equiv.Perm.exists_extending_pair center c inj c.injective
  let e := base.trans π
  have zero (a : A) : e.symm (c a) = ⟨a,⟨0,hw a⟩⟩ := by
    rw [Equiv.symm_apply_eq]
    exact (fixed a).symm
  let L : Branch (Fin m) A :=
    ⟨fun i => (e.symm i).1,c,fun a => congrArg Sigma.fst (zero a)⟩
  refine ⟨L,?_,rfl⟩
  funext a
  calc
    _ = ∑ i : Fin m, if (e.symm i).1 = a then (1:ℕ) else 0 := by
      rw [← sum_filter]
      simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
      rfl
    _ = ∑ s : (Σ b, Fin (w b)), if s.1 = a then (1:ℕ) else 0 :=
      Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    _ = w a := by
      rw [Fintype.sum_sigma,sum_eq_single a]
      · simp
      · intro b _ h
        simp [h]
      simp

theorem build_trees (w : A → ℕ) (v : B → ℕ) (hw : ∀ a, 0 < w a) (hv : ∀ b, 0 < v b)
    (sw : ∑ a, w a = m) (sv : ∑ b, v b = m)
    (space : Fintype.card A + Fintype.card B ≤ m) :
    ∃ T : Trees (Fin m) A B, T.left.weight = w ∧ T.right.weight = v := by
  have enough : Fintype.card (A ⊕ B) ≤ m := by rwa [Fintype.card_sum]
  let both := (Fintype.equivFin (A ⊕ B)).toEmbedding.trans (Fin.castLEEmb enough)
  obtain ⟨L,l,cl⟩ := branch_at w hw sw (Function.Embedding.inl.trans both)
  obtain ⟨R,r,cr⟩ := branch_at v hv sv (Function.Embedding.inr.trans both)
  have dis (i : Fin m) (hl : L.center i) (hr : R.center i) : False := by
    unfold Branch.center at hl hr
    rw [cl] at hl
    rw [cr] at hr
    have same : both (.inl (L.tag i)) = both (.inr (R.tag i)) := hl.trans hr.symm
    exact Sum.inl_ne_inr (both.injective same)
  exact ⟨⟨L,R,dis⟩,l,r⟩

#print axioms branch_at
#print axioms build_trees
end
end Regular

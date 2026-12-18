import TreeCover
/-! Non-root support is fixed at every positive scale. Each permitted
incidence is used. Even removing a single cover destroys regularity. -/
namespace Regular
open Finset
open scoped Classical
noncomputable section
variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]

def occ (f : I → ℕ) := (univ.filter fun i => 0 < f i).card

def outside (p : Paths I A B) := occ p.diag + occ p.low + occ p.high

def forced (T : Trees I A B) :=
  Fintype.card I + T.left.leaves.card + T.right.leaves.card

omit [Fintype A] in
theorem Branch.count_occ (f : Branch I A) {t : ℕ} (ht : 0 < t) :
    occ (f.unit t) = f.leaves.card := by
  unfold occ Branch.leaves
  congr 1
  ext i
  rw [mem_filter,mem_filter]
  by_cases h : f.center i <;> simp [Branch.unit,h,ht]

theorem Branch.split (f : Branch I A) :
    f.leaves.card + Fintype.card A = Fintype.card I := by
  have inj := Function.LeftInverse.injective f.section_eq
  have e : univ.filter f.center = univ.image f.tip := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_image]
    exact ⟨fun h => ⟨f.tag i,h⟩,by rintro ⟨a,rfl⟩; exact f.at_tip a⟩
  have u := card_filter_add_card_filter_not (s:=univ) f.center
  rw [e,card_image_of_injective _ inj,card_univ,card_univ,add_comm] at u
  exact u

theorem forced_total (T : Trees I A B) :
    forced T + Fintype.card A + Fintype.card B = 3 * Fintype.card I := by
  unfold forced
  have := T.left.split
  have := T.right.split
  omega

variable {T : Trees I A B} {P : Paths I A B} {t : ℕ}

omit [Fintype A] [Fintype B] in
theorem Trees.diag_pos (T : Trees I A B) (ht : 0 < t) (i : I) : 0 < T.base t i :=
  Nat.sub_pos_of_lt (T.room ht i)

theorem Balanced.cost (h : Balanced T P t) (ht : 0 < t) :
    outside P = forced T := by
  have e : occ (T.base t) = Fintype.card I := by
    simp [occ,T.diag_pos ht]
  rw [h.fixed.1]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) e (T.left.count_occ ht)) (T.right.count_occ ht)

theorem Balanced.essential (h : Balanced T P t) (ht : 0 < t) :
    (∀ i, 0 < P.diag i) ∧
    (∀ i ∈ T.left.leaves, 0 < P.low i) ∧
    (∀ i ∈ T.right.leaves, 0 < P.high i) ∧
    (∀ a, 0 < rows P.cross a) ∧ (∀ b, 0 < cols P.cross b) := by
  obtain ⟨fixed,hr,hc⟩ := h.fixed
  refine ⟨?_,?_,?_,fun a => (hr a).symm ▸ Nat.mul_pos (T.left.pos a) ht,
    fun b => (hc b).symm ▸ Nat.mul_pos (T.right.pos b) ht⟩
  · rw [fixed]
    exact T.diag_pos ht
  · intro i hi
    rw [fixed]
    change 0 < T.left.unit t i
    rw [Branch.unit,ite_eq_right (mem_filter.mp hi).2]
    exact ht
  · intro i hi
    rw [fixed]
    change 0 < T.right.unit t i
    rw [Branch.unit,ite_eq_right (mem_filter.mp hi).2]
    exact ht

#print axioms Balanced.cost
#print axioms Balanced.essential
#print axioms forced_total
end
end Regular

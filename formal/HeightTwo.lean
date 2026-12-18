import Assignment
import ProjectionCount

/-! Exact threshold for the number of distinct histories, both with
minimum total multiplicity and without a bound on total multiplicity. -/
namespace Regular
open Finset
open scoped Classical
noncomputable section
variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]

def support (P : Paths I A B) := outside P + cells P.cross
def possible (T : Trees I A B) (t k : ℕ) :=
  ∃ P : Paths I A B, Balanced T P t ∧ support P ≤ k

theorem feasible (T : Trees I A B) : ∃ P : Paths I A B, Balanced T P 1 := by
  let x := fun a b => (univ.filter (fun i => T.left.tag i = a ∧ T.right.tag i = b)).card
  have h : Matches T 1 x := by
    constructor
    · intro a
      simpa [rows,x,Branch.weight,filter_filter] using
        (sum_fiberwise (s:=univ.filter (fun i => T.left.tag i = a))
          (g:=T.right.tag) (f:=fun _ : I => (1 : ℕ)))
    · intro b
      simpa [cols,x,Branch.weight,filter_filter,and_comm] using
        (sum_fiberwise (s:=univ.filter (fun i => T.right.tag i = b))
          (g:=T.left.tag) (f:=fun _ : I => (1 : ℕ)))
  exact ⟨_, h.extend Nat.one_pos⟩

theorem threshold (T : Trees I A B) :
    let k := 3*Fintype.card I - Fintype.card B
    ((∃ t : ℕ, 0 < t ∧ possible T t k) ↔ Assignment T.left.weight T.right.weight) ∧
    (possible T 1 k ↔ Assignment T.left.weight T.right.weight) := by
  intro k
  have cost : k = forced T + Fintype.card A := by
    have := forced_total T
    unfold k
    omega
  have out : (∃ t : ℕ, 0 < t ∧ possible T t k) → Assignment T.left.weight T.right.weight := by
    rintro ⟨t,ht,P,h,small⟩
    rw [support,h.cost ht,cost] at small
    exact extract ht T.left.pos h.fixed.2.1 h.fixed.2.2 (Nat.le_of_add_le_add_left small)
  have back : Assignment T.left.weight T.right.weight → possible T 1 k := by
    intro ha
    obtain ⟨x,l,r,e⟩ := realize ha
    have m : Matches T 1 x := ⟨l,r⟩
    have h := m.extend Nat.one_pos
    refine ⟨_,h,?_⟩
    rw [support,h.cost Nat.one_pos,cost]
    exact Nat.add_le_add_left e _
  exact ⟨⟨out,fun ha => ⟨1,Nat.one_pos,back ha⟩⟩,⟨fun h => out ⟨1,Nat.one_pos,h⟩,back⟩⟩

def Triples (w : A → ℕ) (B : Type) [Fintype B] (d : ℕ) : Prop :=
  ∃ f : A → B, ∀ b, (univ.filter (fun a => f a = b)).card = 3 ∧
    ∑ a ∈ univ.filter (fun a => f a = b), w a = d

theorem threes (w : A → ℕ) (B : Type) [Fintype B] (d : ℕ)
    (hd : 0 < d) (lo : ∀ a, d < 4*w a) (hi : ∀ a, 2*w a < d) :
    Assignment w (fun _ : B => d) ↔ Triples w B d := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨f,fun b => ⟨?_,h b⟩⟩
    let s := univ.filter (fun a => f a = b)
    have eq : ∑ a ∈ s, w a = d := h b
    have u : s.card * (d+1) ≤ 4*d := by
      have r := sum_le_sum (s:=s) (fun i _ => show d+1 ≤ 4*w i from lo i)
      simpa [← mul_sum,eq] using r
    have v : 2*d+s.card ≤ s.card*d := by
      have r := sum_le_sum (s:=s) (fun i _ => show 2*w i + 1 ≤ d from hi i)
      simpa [sum_add_distrib,← mul_sum,eq] using r
    change s.card = 3
    have sa : s.card < 4 := by
      by_contra! no
      have := Nat.mul_le_mul_right (d+1) no
      omega
    have sb : 2 < s.card := by
      by_contra! no
      have := Nat.mul_le_mul_right d no
      have e : 0 < s.card := by
        by_contra! hn
        rw [Nat.eq_zero_of_le_zero hn,zero_mul] at v
        omega
      omega
    omega
  rintro ⟨f,h⟩
  exact ⟨f,fun b => (h b).2⟩

#print axioms feasible
#print axioms threshold
#print axioms threes
end
end Regular

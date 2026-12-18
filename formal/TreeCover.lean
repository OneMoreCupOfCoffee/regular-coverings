import Branch

/-! Exact path multiplicities on three ranks. At non-root middle i
the path (i,i,i) is always legal. A leaf x on the lower side also gives
(x,tip(tag x),tip(tag x)), and dually on the upper side. Disjointness
of the centers prevents any further non-root paths. At the global root
all pairs of branch centers are legal. -/
namespace Regular
open Finset
open scoped Classical
noncomputable section
variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]

structure Trees (I A B : Type) where
  left : Branch I A
  right : Branch I B
  disjoint : ∀ i, left.center i → ¬right.center i

def rows (x : A → B → ℕ) (a : A) := ∑ b, x a b
def cols (x : A → B → ℕ) (b : B) := ∑ a, x a b

structure Paths (I A B : Type) where
  diag : I → ℕ
  low : I → ℕ
  high : I → ℕ
  cross : A → B → ℕ

variable (T : Trees I A B) (P : Paths I A B)

def Paths.mid (i : I) := P.diag i + T.left.up P.low i + T.right.up P.high i
def Paths.bot (i : I) := P.diag i + P.low i + T.right.up P.high i +
  T.left.root (rows P.cross) i
def Paths.top (i : I) := P.diag i + P.high i + T.left.up P.low i +
  T.right.root (cols P.cross) i

structure Balanced (t : ℕ) : Prop where
  zeroL : ∀ i, T.left.center i → P.low i = 0
  zeroR : ∀ i, T.right.center i → P.high i = 0
  bottom : ∀ i, P.bot T i = (Fintype.card I+1)*t
  middle : ∀ i, P.mid T i = Fintype.card I*t
  root : ∑ a, rows P.cross a = Fintype.card I*t
  upper : ∀ i, P.top T i = (Fintype.card I+1)*t

def Matches (t : ℕ) (x : A → B → ℕ) : Prop :=
  (∀ a, rows x a = T.left.weight a * t) ∧ (∀ b, cols x b = T.right.weight b * t)

def Trees.base (t : ℕ) (i : I) :=
  Fintype.card I*t - (T.left.up (T.left.unit t) i + T.right.up (T.right.unit t) i)

def Trees.complete (t : ℕ) (x : A → B → ℕ) : Paths I A B :=
  ⟨T.base t,T.left.unit t,T.right.unit t,x⟩

variable {T P} {t : ℕ}

theorem Balanced.fixed (h : Balanced T P t) :
    P = T.complete t P.cross ∧ Matches T t P.cross := by
  obtain ⟨l,rl⟩ := T.left.force (t:=t) (r:=rows P.cross) h.zeroL (by
    intro i
    have e := h.bottom i
    have u := h.middle i
    rw [Nat.add_mul,one_mul] at e
    unfold Paths.bot at e
    unfold Paths.mid at u
    omega)
  obtain ⟨r,rr⟩ := T.right.force (t:=t) (r:=cols P.cross) h.zeroR (by
    intro i
    have e := h.upper i
    have u := h.middle i
    rw [Nat.add_mul,one_mul] at e
    unfold Paths.top at e
    unfold Paths.mid at u
    omega)
  have d : P.diag = T.base t := by
    funext i
    have u := h.middle i
    unfold Paths.mid at u
    rw [l,r] at u
    unfold Trees.base
    omega
  exact ⟨by rw [Trees.complete,← d,← l,← r],rl,rr⟩

omit [Fintype A] [Fintype B] in
theorem Trees.room (T : Trees I A B) (ht : 0 < t) (i : I) :
    T.left.up (T.left.unit t) i + T.right.up (T.right.unit t) i < Fintype.card I*t := by
  rw [T.left.unit_up,T.right.unit_up,← Nat.add_mul]
  apply Nat.mul_lt_mul_of_pos_right _ ht
  by_cases h : T.left.center i
  · simpa [T.right.none (T.disjoint i h)] using T.left.small i
  simpa [T.left.none h] using T.right.small i

theorem Branch.sum (f : Branch I A) : ∑ a, f.weight a = Fintype.card I := by
  simpa [weight] using (Finset.sum_fiberwise (s:=(univ : Finset I)) (g:=f.tag) (f:=fun _ : I => (1 : ℕ)))

theorem Matches.extend {x : A → B → ℕ} (h : Matches T t x) (ht : 0 < t) :
    Balanced T (T.complete t x) t := by
  have e (i) : (T.complete t x).mid T i = Fintype.card I*t := by
    have room := T.room ht i
    simp only [Paths.mid,Trees.complete,Trees.base]
    omega
  refine ⟨fun i hi => ite_eq_left hi,fun i hi => ite_eq_left hi,?_,e,?_,?_⟩
  · intro i
    have u := e i
    have m := T.left.make t _ h.1 i
    simp only [Paths.mid,Paths.bot,Trees.complete,add_mul,one_mul] at u ⊢
    omega
  · change ∑ a, rows x a = _
    simp_rw [h.1]
    rw [← sum_mul,T.left.sum]
  · intro i
    have u := e i
    have m := T.right.make t _ h.2 i
    simp only [Paths.mid,Paths.top,Trees.complete,add_mul,one_mul] at u ⊢
    omega

#print axioms Balanced.fixed
#print axioms Trees.room
#print axioms Branch.sum
#print axioms Matches.extend
end
end Regular

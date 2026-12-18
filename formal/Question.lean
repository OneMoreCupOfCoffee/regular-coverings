import HeightTwo
import Raw
import Triples

/-!
A decision threshold for actual positive integer multiplicities of the
full paths in two subdivided trees. All allowed non-root paths are
recorded by diag, low and high. The root paths are indexed by A × B.
Both the data realization and the universal quantifier over realizations
are important for the reduction.
-/
namespace Review
open Regular Finset
open scoped Classical
noncomputable section

def minimumTotal {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
    (T : Trees I A B) (k : ℕ) : Prop := possible T 1 k

def anyTotal {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
    (T : Trees I A B) (k : ℕ) : Prop :=
  ∃ P : Paths I A B, Uniform T P ∧ support P ≤ k

def indispensable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
    (T : Trees I A B) : Prop :=
  (∃ P, Balanced T P 1) ∧
  ∀ P, Uniform T P →
    (∀ i, 0 < P.diag i) ∧
    (∀ i ∈ T.left.leaves, 0 < P.low i) ∧
    (∀ i ∈ T.right.leaves, 0 < P.high i) ∧
    (∀ a, 0 < rows P.cross a) ∧ (∀ b, 0 < cols P.cross b)

def construction : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] (m : ℕ) (w : A → ℕ) (v : B → ℕ),
    (∀ a, 0 < w a) → (∀ b, 0 < v b) → (∑ a, w a) = m → (∑ b, v b) = m →
    Fintype.card A + Fintype.card B ≤ m →
    ∃ T : Trees (Fin m) A B, T.left.weight = w ∧ T.right.weight = v

def reduction : Prop :=
  ∀ (I A B : Type) [Fintype I] [Fintype A] [Fintype B] (T : Trees I A B),
    0 < Fintype.card I →
    let k := 3 * Fintype.card I - Fintype.card B
    indispensable T ∧
    (anyTotal T k ↔ Assignment T.left.weight T.right.weight) ∧
    (minimumTotal T k ↔ Assignment T.left.weight T.right.weight)

def partition : Prop :=
  ∀ (q d : ℕ), 0 < q → 4 ≤ d → ∀ w : Fin (3*q) → ℕ,
    (∑ a, w a) = q*d → (∀ a, d < 4*w a) → (∀ a, 2*w a < d) →
    let Model := Trees (Fin (q*d)) (Fin (3*q)) (Fin q)
    let realizes : Model → Prop := fun T => T.left.weight = w ∧ ∀ b, T.right.weight b = d
    let k := 3*(q*d)-q
    (∃ T : Model, realizes T) ∧
      ∀ T : Model, realizes T → indispensable T ∧
        (anyTotal T k ↔ Triples w (Fin q) d) ∧
        (minimumTotal T k ↔ Triples w (Fin q) d)

/-- Count repetitions directly by the three actual vertices of each path. -/
def fromPaths {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
    (T : Trees I A B) (k : ℕ) : Prop :=
  ∃ v : T.PathIndex → ℕ, (univ.filter (fun i => 0 < v i)).card ≤ k ∧
    ∃ l d u : ℕ, 0 < d ∧
      (∀ i, (∑ p, if (T.decode p).1 = i then v p else 0) = l) ∧
      (∀ z, (∑ p, @ite ℕ ((T.decode p).2.1 = z) (Classical.propDecidable _) (v p) 0) = d) ∧
      (∀ i, (∑ p, if (T.decode p).2.2 = i then v p else 0) = u)

def faithful : Prop :=
  ∀ (I A B : Type) [Fintype I] [Fintype A] [Fintype B] (T : Trees I A B),
    Function.Bijective T.decodeLegal ∧ ∀ k, (fromPaths T k ↔ anyTotal T k)

def results : Prop := construction ∧ reduction ∧ partition ∧ faithful
end
end Review

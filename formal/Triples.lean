import TreeCover

/-! Faithfulness of the four path families. Here a legal triple is defined
directly from the two independent incidence relations. The middle type
has a global root and one copy of each non-root index. -/
namespace Regular
open Finset
open scoped Classical
noncomputable section
variable {I A B : Type}

def allowed (f : Branch I A) (i : I) (z : Option I) : Prop :=
  z = some i ∨ z = (if f.center i then none else some (f.tip (f.tag i)))

theorem allowed_root (f : Branch I A) (i : I) :
    allowed f i none ↔ f.center i := by
  unfold allowed
  by_cases h : f.center i <;> simp [h]

variable [Fintype I]

theorem allowed_some (f : Branch I A) (i x : I) :
    allowed f i (some x) ↔ x = i ∨ i ∈ f.leaves ∧ x = f.tip (f.tag i) := by
  unfold allowed
  by_cases h : f.center i <;> simp [h,Branch.leaves]

namespace Trees
variable (T : Trees I A B)

abbrev PathIndex := (A × B) ⊕ I ⊕ ↥T.left.leaves ⊕ ↥T.right.leaves

def decode : T.PathIndex → I × Option I × I
  | .inl (a,b) => (T.left.tip a, none, T.right.tip b)
  | .inr (.inl i) => (i, some i, i)
  | .inr (.inr (.inl i)) =>
    (i.val, some (T.left.tip (T.left.tag i.val)), T.left.tip (T.left.tag i.val))
  | .inr (.inr (.inr k)) =>
    (T.right.tip (T.right.tag k.val), some (T.right.tip (T.right.tag k.val)), k.val)

def Legal (t : I × Option I × I) : Prop :=
  allowed T.left t.1 t.2.1 ∧ allowed T.right t.2.2 t.2.1

theorem decode_legal (i : T.PathIndex) : T.Legal (T.decode i) := by
  rcases i with ⟨a,b⟩|i|i|k
  · exact ⟨(allowed_root _ _).mpr (T.left.at_tip a),
      (allowed_root _ _).mpr (T.right.at_tip b)⟩
  · exact ⟨Or.inl rfl,Or.inl rfl⟩
  · exact ⟨(allowed_some _ _ _).mpr (Or.inr ⟨i.property,rfl⟩),Or.inl rfl⟩
  · exact ⟨Or.inl rfl,(allowed_some _ _ _).mpr (Or.inr ⟨k.property,rfl⟩)⟩

def readIndex : I × Option I × I → T.PathIndex
  | (i,none,k) => .inl (T.left.tag i,T.right.tag k)
  | (i,some x,k) =>
    if h : i ∈ T.left.leaves ∧ x ≠ i then .inr (.inr (.inl ⟨i,h.1⟩))
    else if h : k ∈ T.right.leaves ∧ x ≠ k then .inr (.inr (.inr ⟨k,h.1⟩))
    else .inr (.inl x)

theorem read_decode : Function.LeftInverse T.readIndex T.decode := by
  rintro (⟨a,b⟩|i|i|k)
  · simp [decode,readIndex,T.left.section_eq,T.right.section_eq]
  · simp [decode,readIndex]
  · have h : T.left.tip (T.left.tag i.val) ≠ i.val := (mem_filter.mp i.property).2
    simp [decode,readIndex,i.property,h]
  · have h : T.right.tip (T.right.tag k.val) ≠ k.val := (mem_filter.mp k.property).2
    simp [decode,readIndex,k.property,h]

theorem decode_injective : Function.Injective T.decode := T.read_decode.injective

theorem decode_onto (t : I × Option I × I) (ok : T.Legal t) :
    ∃ i, T.decode i = t := by
  rcases t with ⟨i,_|x,k⟩
  · obtain ⟨l,r⟩ := ok
    refine ⟨.inl (T.left.tag i,T.right.tag k),?_⟩
    have hl : T.left.tip (T.left.tag i) = i := (allowed_root _ _).mp l
    have hr : T.right.tip (T.right.tag k) = k := (allowed_root _ _).mp r
    simp [decode,hl,hr]
  have hl := (allowed_some T.left i x).mp ok.1
  have hr := (allowed_some T.right k x).mp ok.2
  rcases hl with rfl|⟨l,le⟩ <;> rcases hr with h|⟨r,re⟩
  · subst k
    exact ⟨.inr (.inl _),rfl⟩
  · refine ⟨.inr (.inr (.inr ⟨k,r⟩)),?_⟩
    simp [decode,← re]
  · refine ⟨.inr (.inr (.inl ⟨i,l⟩)),?_⟩
    simp [decode,← le,h]
  · have lc : T.left.center x := le.symm ▸ T.left.at_tip (T.left.tag i)
    have rc : T.right.center x := re.symm ▸ T.right.at_tip (T.right.tag k)
    exact (T.disjoint x lc rc).elim

def decodeLegal (i : T.PathIndex) : {t // T.Legal t} :=
  ⟨T.decode i,T.decode_legal i⟩

theorem triples_bijective : Function.Bijective T.decodeLegal := by
  constructor
  · intro i j h
    exact T.decode_injective (congrArg Subtype.val h)
  · intro t
    obtain ⟨i,hi⟩ := T.decode_onto _ t.property
    exact ⟨i,Subtype.ext hi⟩

def triplesEquiv : T.PathIndex ≃ {t // T.Legal t} :=
  Equiv.ofBijective T.decodeLegal T.triples_bijective

#print axioms Regular.allowed_root
#print axioms Regular.allowed_some
#print axioms decode_legal
#print axioms read_decode
#print axioms decode_injective
#print axioms decode_onto
#print axioms triples_bijective
end Trees
end
end Regular

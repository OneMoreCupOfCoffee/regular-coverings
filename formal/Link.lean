import Question
import BuildTrees
import ActualCount
import Incidence

namespace Review
open Regular Finset
open scoped Classical

theorem first : construction := by
  intro A B _ _ m
  exact build_trees

theorem second : reduction := by
  intro I A B _ _ _ T hm k
  have eq : anyTotal T k ↔ ∃ t : ℕ, 0 < t ∧ possible T t k := by
    constructor
    · rintro ⟨P,h,small⟩
      obtain ⟨t,ht,b⟩ := (uniform_iff T P hm).mp h
      exact ⟨t,ht,P,b,small⟩
    rintro ⟨t,ht,P,b,small⟩
    exact ⟨P,(uniform_iff T P hm).mpr ⟨t,ht,b⟩,small⟩
  refine ⟨⟨feasible T,?_⟩,eq.trans (threshold T).1,(threshold T).2⟩
  intro P hp
  obtain ⟨t,ht,h⟩ := (uniform_iff T P hm).mp hp
  exact h.essential ht

theorem third : partition := by
  intro q d hq hd w hw lo hi Model realizes k
  have pos : 0 < d := by omega
  have space : Fintype.card (Fin (3*q)) + Fintype.card (Fin q) ≤ q*d := by
    simp only [Fintype.card_fin]
    have e := Nat.mul_le_mul_left q hd
    omega
  refine ⟨?_,?_⟩
  · obtain ⟨T,l,r⟩ := first _ _ (q*d) w (fun _ : Fin q => d)
      (fun i => by have := lo i; omega) (fun _ => pos) hw (by simp) space
    exact ⟨T,l,fun b => congrFun r b⟩
  intro T h
  obtain ⟨l,r⟩ := h
  have spec := second _ _ _ T (by rw [Fintype.card_fin]; exact Nat.mul_pos hq pos)
  simp only [Fintype.card_fin,l,funext r] at spec
  have triple := threes w (Fin q) d pos lo hi
  exact ⟨spec.1,spec.2.1.trans triple,spec.2.2.trans triple⟩

theorem fourth : faithful := by
  intro I A B _ _ _ T
  refine ⟨T.triples_bijective,fun k => ?_⟩
  have count (v : T.PathIndex → ℕ) :
      ∀ g : I × Option I × I → Prop,
        hits T (asPaths T v) g = ∑ p, if g (T.decode p) then v p else 0 := by
    have h : mass T (asPaths T v) = v := by
      funext i
      rcases i with ⟨a,b⟩ | i | ⟨i,hi⟩ | ⟨i,hi⟩ <;> simp [mass,asPaths, *]
    intro g
    rw [hits,h]
  constructor
  · rintro ⟨v,s,l,d,u,hd,bot,mid,top⟩
    obtain ⟨offL,offR,card⟩ := Regular.inject T v
    obtain ⟨l₁,m₁,r₁,u₁⟩ := incidence T (asPaths T v) offL offR
    simp only [count] at l₁ m₁ r₁ u₁
    exact ⟨asPaths T v,⟨l,d,u,hd,fun i => (l₁ i).symm.trans (bot i),
      fun i => (m₁ i).symm.trans (mid (some i)),r₁.symm.trans (mid none),
      fun i => (u₁ i).symm.trans (top i),offL,offR⟩,card.le.trans s⟩
  rintro ⟨P,⟨l,d,u,hd,bot,mid,r,top,offL,offR⟩,s⟩
  obtain ⟨v,eq⟩ := Regular.project T P offL offR
  subst P
  obtain ⟨l₁,m₁,r₁,u₁⟩ := incidence T (asPaths T v) offL offR
  simp only [count] at l₁ m₁ r₁ u₁
  refine ⟨v,(Regular.inject T v).2.2.symm.le.trans s,l,d,u,hd,
    fun i => (l₁ i).trans (bot i),?_,fun i => (u₁ i).trans (top i)⟩
  rintro (_|i)
  · exact r₁.trans r
  exact (m₁ i).trans (mid i)

#print axioms fourth
#print axioms first
#print axioms second
#print axioms third
end Review

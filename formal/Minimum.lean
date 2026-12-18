import ActualCount
import Incidence
import Question

/-! Separate supplement to the original review. The variables in directAt are
assigned to the legal triples themselves, without referring to Paths or
assuming their rank frequencies. -/
namespace Review
open Regular Finset
open scoped Classical
noncomputable section
variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]

private theorem rank_total {C J : Type} [Fintype C] [Fintype J]
    (v : C → ℕ) (f : C → J) (a : ℕ)
    (h : ∀ i, (∑ p, if f p = i then v p else 0) = a) :
    ∑ p, v p = Fintype.card J * a := by
  calc
    _ = ∑ p, ∑ i, if f p = i then v p else 0 := by simp
    _ = ∑ _i : J, a := by rw [sum_comm]; exact sum_congr rfl fun i _ => h i
    _ = _ := by simp

/-- Total N and support at most k, with uniform frequencies within each rank. -/
def directAt (T : Trees I A B) (k N : ℕ) : Prop :=
  0 < N ∧ ∃ v : {p // T.Legal p} → ℕ,
    (univ.filter (fun p => 0 < v p)).card ≤ k ∧ (∑ p, v p) = N ∧
    ∃ l d u : ℕ,
      (∀ i, (∑ p, if p.val.1 = i then v p else 0) = l) ∧
      (∀ z, (∑ p, @ite ℕ (p.val.2.1 = z) (Classical.propDecidable _) (v p) 0) = d) ∧
      (∀ i, (∑ p, if p.val.2.2 = i then v p else 0) = u)

omit [Fintype A] [Fintype B] in
theorem direct_lcm (T : Trees I A B) (k N : ℕ) (h : directAt T k N) :
    Nat.lcm (Fintype.card I) (Fintype.card I + 1) ∣ N := by
  obtain ⟨_,v,_,total,l,d,_,bot,mid,_⟩ := h
  have low := rank_total v (fun p => p.val.1) l bot
  have middle := rank_total v (fun p => p.val.2.1) d mid
  rw [Fintype.card_option] at middle
  exact Nat.lcm_dvd ⟨l,total.symm.trans low⟩ ⟨d,total.symm.trans middle⟩

theorem consecutive_lcm (m : ℕ) : Nat.lcm m (m+1) = m * (m+1) :=
  Nat.lcm_eq_mul_iff.mpr (Or.inr (Or.inr (by simp)))

private theorem coordinates (T : Trees I A B) (v : {p // T.Legal p} → ℕ) :
    let P := asPaths T (v ∘ T.triplesEquiv)
    support P = (univ.filter (fun p => 0 < v p)).card ∧
    ∀ g : I × Option I × I → Prop,
      hits T P g = ∑ p, if g p.val then v p else 0 := by
  let w := v ∘ T.triplesEquiv
  have hw : mass T (asPaths T w) = w := by
    funext i
    rcases i with ⟨a,b⟩ | i | ⟨i,hi⟩ | ⟨i,hi⟩ <;> simp [mass,asPaths, *]
  dsimp only
  constructor
  · rw [(Regular.inject T w).2.2,card_filter,card_filter]
    exact T.triplesEquiv.sum_comp (fun p => if 0 < v p then 1 else 0)
  intro g
  rw [hits,hw]
  exact T.triplesEquiv.sum_comp (fun p => if g p.val then v p else 0)

/-- Scale one is exactly uniform coverage of the actual legal triples
at the indicated total, for every support budget. -/
theorem minimum_direct (T : Trees I A B) (hm : 0 < Fintype.card I) (k : ℕ) :
    possible T 1 k ↔ directAt T k (Fintype.card I * (Fintype.card I + 1)) := by
  constructor
  · rintro ⟨P,b,s⟩
    obtain ⟨w,hw⟩ := Regular.project T P b.zeroL b.zeroR
    let v := w ∘ T.triplesEquiv.symm
    have hv : asPaths T (v ∘ T.triplesEquiv) = P := by
      have : v ∘ T.triplesEquiv = w := by funext i; simp [v]
      rw [this,hw]
    have coords := coordinates T v
    dsimp only at coords
    rw [hv] at coords
    obtain ⟨size,counts⟩ := coords
    obtain ⟨l,m,r,u⟩ := incidence T P b.zeroL b.zeroR
    simp only [counts] at l m r u
    have bot : ∀ i : I, (∑ p, if p.val.1 = i then v p else 0) = Fintype.card I + 1 :=
      fun i => (l i).trans ((b.bottom i).trans (Nat.mul_one _))
    refine ⟨Nat.mul_pos hm (Nat.succ_pos _),v,size.symm.le.trans s,
      rank_total v (fun p => p.val.1) _ bot,_,Fintype.card I,Fintype.card I + 1,bot,?_,
      fun i => (u i).trans ((b.upper i).trans (Nat.mul_one _))⟩
    rintro (_|i)
    · exact r.trans (b.root.trans (Nat.mul_one _))
    exact (m i).trans ((b.middle i).trans (Nat.mul_one _))
  rintro ⟨_,v,s,total,l,d,u,bot,mid,top⟩
  have low := rank_total v (fun p => p.val.1) l bot
  have middle := rank_total v (fun p => p.val.2.1) d mid
  have high := rank_total v (fun p => p.val.2.2) u top
  rw [Fintype.card_option] at middle
  have el := Nat.eq_of_mul_eq_mul_left hm (low.symm.trans total)
  have eu := Nat.eq_of_mul_eq_mul_left hm (high.symm.trans total)
  have ed := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) (middle.symm.trans
    (total.trans (Nat.mul_comm _ _)))
  subst l d u
  let w := v ∘ T.triplesEquiv
  obtain ⟨offL,offR,_⟩ := Regular.inject T w
  obtain ⟨size,counts⟩ := coordinates T v
  obtain ⟨left,m,r,right⟩ := incidence T (asPaths T w) offL offR
  simp only [w,counts] at left m r right
  refine ⟨asPaths T w,⟨offL,offR,?_,?_,?_,?_⟩,size.le.trans s⟩
  · exact fun i => (left i).symm.trans ((bot i).trans (Nat.mul_one _).symm)
  · exact fun i => (m i).symm.trans ((mid (some i)).trans (Nat.mul_one _).symm)
  · exact r.symm.trans ((mid none).trans (Nat.mul_one _).symm)
  · exact fun i => (right i).symm.trans ((top i).trans (Nat.mul_one _).symm)

theorem minimum_attained (T : Trees I A B) (hm : 0 < Fintype.card I) :
    let L := Fintype.card I * (Fintype.card I + 1)
    (∃ k, directAt T k L) ∧ ∀ k N, directAt T k N → L ≤ N := by
  obtain ⟨P,b⟩ := feasible T
  refine ⟨⟨support P,(minimum_direct T hm _).mp ⟨P,b,le_rfl⟩⟩,?_⟩
  intro k N h
  have dvd := direct_lcm T k N h
  rw [consecutive_lcm] at dvd
  exact Nat.le_of_dvd h.1 dvd

#print axioms direct_lcm
#print axioms consecutive_lcm
#print axioms minimum_direct
#print axioms minimum_attained
end
end Review

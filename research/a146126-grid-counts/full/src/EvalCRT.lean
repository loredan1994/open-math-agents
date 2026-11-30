import EvalHint
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Basic

namespace GridEval

def modOK (M : Int) (P : Problem) (t : Nat → Entry) (hint : Hint) (orient : Nat → Nat → Nat) (j : Nat) : Bool :=
  let r:=t j
  if r.key=0 then r.value % M == 1 % M else
    let d:=P.divisor r.key r.pivot
    P.valid r.key && d != 0 &&
      (readOracle (lookupHint t hint orient j) (P.terms r.key r.pivot)).map (· % M)
        == some (((d:Int)*r.value)%M)

/-- Every coefficient of a packed recurrence agrees with the scalar recurrence modulo p. -/
def modSatisfies (p : Int) (P : Problem) (v : Nat → Int) : Prop :=
  v 0 ≡ 1 [ZMOD p] ∧ ∀ s i, P.valid s = true → 0 < P.divisor s i →
    (P.divisor s i : Int) * v s ≡ ((P.terms s i).map (fun (t : Term) => t.2 * v t.1)).sum [ZMOD p]

theorem sumOracle_mod {p : Int} {v : Nat → Int} {get : Nat → Option Int} (xs : List Term)
    (hg : ∀ t ∈ xs, ∀ x, get t.1 = some x → x ≡ v t.1 [ZMOD p]) {z : Int} (h : readOracle get xs = some z) :
    z ≡ (xs.map fun t => t.2*v t.1).sum [ZMOD p] := by
  induction xs generalizing z with
  | nil => have := (by simpa [readOracle] using h.symm : z=0); simp [this]
  | cons t ts ih =>
    rcases t with ⟨k,c⟩
    cases hk : get k with
    | none => simp [readOracle,hk] at h
    | some a =>
      cases hp : readOracle get ts with
      | none => simp [readOracle,hk,hp] at h
      | some b =>
        simp [readOracle,hk,hp] at h
        subst z
        exact ((hg (k,c) (by simp) a hk).mul_left c).add (ih (fun t ht => hg t (by simp [ht])) hp)

theorem mod_cancel {p d x y : Int} (cp : IsCoprime p d) (h : d*x ≡ d*y [ZMOD p]) : x ≡ y [ZMOD p] := by
  apply Int.modEq_iff_dvd.mpr
  apply cp.dvd_of_dvd_mul_left
  rw [mul_sub]
  exact Int.modEq_iff_dvd.mp h

theorem crt_sound {P : Problem} {v : Nat → Int} {M p : Int} (pd : p ∣ M) (hv : modSatisfies p P v)
    (cp : ∀ s i, P.valid s = true → 0 < P.divisor s i → IsCoprime p (P.divisor s i : Int))
    (table : Nat → Entry) (hint : Hint) (orient : Nat → Nat → Nat)
    (sym : ∀ s i, P.valid s = true → 0 < P.divisor s i →
      ∀ t ∈ P.terms s i, ∀ g, v (orient g t.1) = v t.1)
    (n : Nat) (checks : ∀ j<n, modOK M P table hint orient j = true)
    (j : Nat) (hj : j<n) : (table j).value ≡ v (table j).key [ZMOD p] := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have check := checks j hj
    by_cases z : (table j).key=0
    · simp [modOK,z] at check
      rw [z]
      exact (Int.ModEq.of_dvd pd check).trans hv.1.symm
    · simp only [modOK,z,↓reduceIte,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at check
      obtain ⟨⟨valid,pos⟩,hcheck⟩ := check
      have hget (t) (ht : t ∈ P.terms (table j).key (table j).pivot) (x : Int)
          (h : lookupHint table hint orient j t.1 = some x) : x ≡ v t.1 [ZMOD p] := by
        simp only [lookupHint] at h
        split at h
        next he =>
          simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at he
          obtain ⟨l,eq⟩ := he
          cases h
          have same := (congrArg v eq).trans (sym _ _ valid (Nat.pos_of_ne_zero pos) _ ht _)
          have result := ih _ l (l.trans hj)
          rwa [same] at result
        next => contradiction
      cases e : readOracle (lookupHint table hint orient j) (P.terms (table j).key (table j).pivot) with
      | none => simp [e] at hcheck
      | some total =>
        simp [e] at hcheck
        have calcSum := sumOracle_mod _ hget e
        have gap := (Int.ModEq.of_dvd pd hcheck).symm.trans calcSum
        exact mod_cancel (cp _ _ valid (Nat.pos_of_ne_zero pos)) (gap.trans (hv.2 _ _ valid (Nat.pos_of_ne_zero pos)).symm)

#print axioms crt_sound
end GridEval

import EvalOracle

namespace GridEval
/-- The hint contains a row number and a symmetry. Neither is trusted. -/
abbrev Hint := Nat → Nat × Nat

def lookupHint (t : Nat → Entry) (hint : Hint) (orient : Nat → Nat → Nat) (stop needle : Nat) : Option Int :=
  let q:=hint needle
  if q.1<stop && (t q.1).key == orient q.2 needle then some (t q.1).value else none

def hintOK (P : Problem) (t : Nat → Entry) (hint : Hint) (orient : Nat → Nat → Nat) (j : Nat) : Bool :=
  let r:=t j
  if r.key=0 then r.value==1 else
    let d:=P.divisor r.key r.pivot
    P.valid r.key && d != 0 &&
      readOracle (lookupHint t hint orient j) (P.terms r.key r.pivot) == some ((d:Int)*r.value)

theorem readOracle_sound_on {v : Nat → Int} {get : Nat → Option Int} (xs : List Term)
    (hg : ∀ t ∈ xs, ∀ x, get t.1 = some x → x = v t.1) {z : Int} (h : readOracle get xs = some z) :
    z = (xs.map fun t => t.2*v t.1).sum := by
  induction xs generalizing z with
  | nil => simpa [readOracle] using h.symm
  | cons t ts ih =>
    rcases t with ⟨k,c⟩
    cases hk : get k with
    | none => simp [readOracle,hk] at h
    | some a =>
      cases hp : readOracle get ts with
      | none => simp [readOracle,hk,hp] at h
      | some b =>
        simp [readOracle,hk,hp] at h
        simp [←h,hg (k,c) (by simp) a hk,ih (fun t ht => hg t (by simp [ht])) hp]

theorem hint_sound {P : Problem} {v : Nat → Int} (hv : satisfies P v)
    (table : Nat → Entry) (hint : Hint) (orient : Nat → Nat → Nat)
    (sym : ∀ s i, P.valid s = true → 0 < P.divisor s i →
      ∀ t ∈ P.terms s i, ∀ g, v (orient g t.1) = v t.1)
    (n : Nat) (checks : ∀ j<n, hintOK P table hint orient j = true)
    (j : Nat) (hj : j<n) : (table j).value = v (table j).key := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have check := checks j hj
    by_cases z : (table j).key=0
    · simpa [hintOK,z,hv.1] using check
    · simp only [hintOK,z,↓reduceIte,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at check
      obtain ⟨⟨valid,pos⟩,hcheck⟩ := check
      have hget (t) (ht : t ∈ P.terms (table j).key (table j).pivot) (x : Int)
          (h : lookupHint table hint orient j t.1 = some x) : x=v t.1 := by
        simp only [lookupHint] at h
        split at h
        next he =>
          simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at he
          obtain ⟨l,eq⟩ := he
          cases h
          exact (ih _ l (l.trans hj)).trans ((congrArg v eq).trans (sym _ _ valid (Nat.pos_of_ne_zero pos) _ ht _))
        next => contradiction
      have eq := readOracle_sound_on _ hget hcheck
      rw [←hv.2 _ _ valid (Nat.pos_of_ne_zero pos)] at eq
      exact mul_left_cancel₀ (by exact_mod_cast pos) eq

#print axioms hint_sound
end GridEval

import EvalPacked

namespace GridEval

structure Entry where
  key : Nat
  pivot : Nat
  value : Int
deriving Inhabited, Repr

/-- The search result is checked for exact agreement with the requested key before use. -/
def seek (t : Nat → Entry) (needle : Nat) : Nat → Nat → Nat → Nat
  | 0,l,_ => l
  | fuel+1,l,h =>
    if h≤l+1 then l else
      let mid:=(l+h)/2
      if (t mid).key ≤ needle then seek t needle fuel mid h else seek t needle fuel l mid

def lookupEarlier (t : Nat → Entry) (stop needle : Nat) : Option Int :=
  let j:=seek t needle (stop.log2+2) 0 stop
  if j<stop && (t j).key==needle then some (t j).value else none

def readOracle (get : Nat → Option Int) : List Term → Option Int
  | [] => some 0
  | (k,c)::xs => do
    let z ← get k
    let tail ← readOracle get xs
    return c*z+tail

theorem readOracle_sound {v : Nat → Int} {get : Nat → Option Int}
    (hg : ∀ k x, get k = some x → x = v k) (xs : List Term) {z : Int}
    (h : readOracle get xs = some z) :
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
        simp [←h,hg _ _ hk,ih hp]

def entryOK (P : Problem) (t : Nat → Entry) (j : Nat) : Bool :=
  let r:=t j
  if r.key=0 then r.value==1 else
    let d:=P.divisor r.key r.pivot
    P.valid r.key && d != 0 &&
      readOracle (lookupEarlier t j) (P.terms r.key r.pivot) == some ((d:Int)*r.value)

theorem oracle_sound {P : Problem} {v : Nat → Int} (hv : satisfies P v)
    (t : Nat → Entry) (n : Nat) (checks : (List.range n).all (entryOK P t) = true)
    (j : Nat) (hj : j<n) : (t j).value = v (t j).key := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have check := (List.all_eq_true.mp checks) j (List.mem_range.mpr hj)
    by_cases z : (t j).key=0
    · simpa [entryOK,z,hv.1] using check
    · simp only [entryOK,z,↓reduceIte,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at check
      obtain ⟨⟨valid,pos⟩,hcheck⟩ := check
      have hget (k : Nat) (x : Int) (h : lookupEarlier t j k = some x) : x=v k := by
        simp only [lookupEarlier] at h
        split at h
        next he =>
          simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at he
          obtain ⟨l,eq⟩ := he
          cases h
          exact (ih _ l (l.trans hj)).trans (congrArg v eq)
        next => contradiction
      have eq := readOracle_sound hget _ hcheck
      rw [←hv.2 _ _ valid (Nat.pos_of_ne_zero pos)] at eq
      exact mul_left_cancel₀ (by exact_mod_cast pos) eq

end GridEval

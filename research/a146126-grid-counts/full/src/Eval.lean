import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Positivity
import Std.Data.TreeMap.Lemmas

namespace GridEval
abbrev Store := Std.TreeMap Nat Int
abbrev Term := Nat × Int
abbrev Row := Nat × Nat

def digit (s i : ℕ) : ℕ := (s >>> (4*i)) % 16
def fits (w s : ℕ) : Bool := (((s ||| 0x888888888) - w) &&& 0x888888888) == 0x888888888

structure Problem where
  valid : Nat → Bool
  divisor : Nat → Nat → Nat
  terms : Nat → Nat → List Term

def satisfies (P : Problem) (v : Nat → Int) : Prop :=
  v 0 = 1 ∧ ∀ s i, P.valid s = true → 0 < P.divisor s i →
    (P.divisor s i : Int) * v s = ((P.terms s i).map (fun (t : Term) => t.2 * v t.1)).sum

def correct (v : Nat → Int) (m : Store) : Prop :=
  ∀ k x, m[k]? = some x → x = v k

def readSum (m : Store) : List Term → Option Int
  | [] => some 0
  | (k,c)::xs => do
      let z ← m[k]?
      let tail ← readSum m xs
      return c*z+tail

theorem readSum_sound {v : Nat → Int} {m : Store} (ok : correct v m)
    (terms : List Term) {val : Int} (h : readSum m terms = some val) :
    val = (terms.map (fun t => t.2 * v t.1)).sum := by
  induction terms generalizing val with
  | nil => simpa [readSum] using h.symm
  | cons t ts ih =>
    rcases t with ⟨k,c⟩
    cases hk : m[k]? with
    | none => simp [readSum,hk] at h
    | some z =>
      cases hp : readSum m ts with
      | none => simp [readSum,hk,hp] at h
      | some p =>
        simp [readSum,hk,hp] at h
        simp [←h,ok _ _ hk,ih hp]

theorem correct_insert (v : Nat → Int) (m : Store) (ok : correct v m)
    (k : Nat) {c : Int} (h : c = v k) : correct v (m.insert k c) := by
  intro j z eq
  by_cases same : k=j
  · subst j
    simpa [h] using eq.symm
  · exact ok _ _ (by simpa [Std.TreeMap.getElem?_insert, same] using eq)

def extend (P : Problem) (m : Store) (r : Row) : Option Store := do
  let s:=r.1
  let col:=r.2
  let d:=P.divisor s col
  guard (P.valid s && d != 0)
  let total ← readSum m (P.terms s col)
  return m.insert s (total / (d:Int))

theorem extend_sound {P : Problem} {v : Nat → Int} (hv : satisfies P v)
    {m m' : Store} (ok : correct v m) (r : Row) (h : extend P m r = some m') :
    correct v m' := by
  rcases r with ⟨s,i⟩
  by_cases valid : P.valid s = true
  · by_cases den : P.divisor s i = 0
    · simp [extend,den] at h
    · cases hs : readSum m (P.terms s i) with
      | none => simp [extend,valid,den,hs] at h
      | some z =>
        simp [extend,valid,den,hs] at h
        subst m'
        apply correct_insert v m ok
        rw [readSum_sound ok _ hs, ←hv.2 _ _ valid (Nat.pos_of_ne_zero den)]
        exact Int.mul_ediv_cancel_left _ (by exact_mod_cast den)
  · simp [extend,valid] at h

def build (P : Problem) (rows : List Row) (m : Store) : Option Store :=
  match rows with
  | [] => some m
  | r::rs => do let m' ← extend P m r; build P rs m'

theorem build_sound {P : Problem} {v : Nat → Int} (hv : satisfies P v) (rs : List Row)
    {m m' : Store} (ok : correct v m) (h : build P rs m = some m') : correct v m' := by
  induction rs generalizing m with
  | nil =>
    have e : m = m' := by simpa [build] using h
    exact e ▸ ok
  | cons r rs ih =>
    cases e : extend P m r with
    | none => simp [build,e] at h
    | some x =>
      apply ih (extend_sound hv ok r e)
      simpa [build,e] using h

def run (P : Problem) (rows : List Row) (last : Nat) : Option Int := do
  let m ← build P rows ((∅ : Store).insert 0 1)
  m[last]?

theorem run_sound {P : Problem} {v : Nat → Int} (hv : satisfies P v)
    (rows : List Row) (last : Nat) {value : Int} (h : run P rows last = some value) :
    v last = value := by
  have zero : correct v (∅ : Store) := by simp [correct]
  have start := correct_insert v _ zero 0 hv.1.symm
  cases e : build P rows ((∅ : Store).insert 0 1) with
  | none => simp [run,e] at h
  | some m =>
    exact (build_sound hv rows start e _ _ (by simpa [run,e] using h)).symm

#print axioms run_sound
end GridEval

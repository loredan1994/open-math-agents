import HistMask
import HistFold
namespace HistAudit
structure Atom where
  tag : ℕ
  base : ℕ
  linear : ℕ
  square : ℕ
  deriving DecidableEq, Inhabited

def Atom.value (a : Atom) (n : ℕ) (f : ℕ → ℤ) : ℤ :=
  if a.tag=0 then 0 else
    let d := n-13
    ((a.base+a.linear*d+a.square*d*d : ℕ) : ℤ) * f (a.tag-1)

/-- Sum the three coefficients while checking that each member has the displayed key. -/
def collect (event : ℕ → Atom) (k : ℕ) : List ℕ → Option (ℕ × ℕ × ℕ)
  | [] => some (0,0,0)
  | i::is => do
    let a := event i
    if a.tag != k then none else
      let (b,c,d) ← collect event k is
      pure (a.base+b,a.linear+c,a.square+d)

theorem collect_sound (event : ℕ → Atom) (k : ℕ) (ids : List ℕ) {b c d : ℕ}
    (ok : collect event k ids=some (b,c,d)) (n : ℕ) (f : ℕ → ℤ) :
    (ids.map (fun i => (event i).value n f)).sum = (Atom.mk k b c d).value n f := by
  induction ids generalizing b c d with
  | nil =>
    simp only [collect,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨rfl,rfl,rfl⟩ := ok
    simp [Atom.value]
  | cons i is ih =>
    by_cases hk : (event i).tag=k
    · cases e : collect event k is with
      | none => simp [collect,hk,e] at ok
      | some v =>
        obtain ⟨bb,cc,dd⟩ := v
        simp only [collect,hk,bne_self_eq_false,if_false,e,Option.bind_some,Option.pure_def,
          Option.some.injEq,Prod.mk.injEq] at ok
        obtain ⟨rfl,rfl,rfl⟩ := ok
        rw [List.map_cons,List.sum_cons,ih e]
        simp only [Atom.value,hk]
        split <;> push_cast <;> ring
    · simp [collect,hk] at ok

structure Bucket (event : ℕ → Atom) where
  data : Atom
  ids : List ℕ
  valid : collect event data.tag ids=some (data.base,data.linear,data.square)

def numericTerms {event : ℕ → Atom} (n : ℕ) (bs : List (Bucket event)) : List HistFold.Term :=
  bs.map fun b =>
    let d := n-13
    if b.data.tag=0 then (0,0) else
      (b.data.tag-1,((b.data.base+b.data.linear*d+b.data.square*d*d : ℕ) : ℤ))

theorem numeric_eval {event : ℕ → Atom} (bs : List (Bucket event)) (n : ℕ) (f : ℕ → ℤ) :
    HistFold.eval f (numericTerms n bs) =
      ((bs.flatMap Bucket.ids).map (fun i => (event i).value n f)).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change _ + HistFold.eval f (numericTerms n bs) = _
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,collect_sound _ _ _ b.valid]
    congr 1
    rcases b with ⟨⟨k,c,l,q⟩,ids,ok⟩
    simp only [Atom.value]
    split <;> simp

theorem numeric_sound {event : ℕ → Atom} (bs : List (Bucket event)) (N n : ℕ) (f : ℕ → ℤ)
    (bits : HardinMask.cover (bs.flatMap Bucket.ids)=2^N-1)
    (len : (bs.flatMap Bucket.ids).length=N) :
    HistFold.eval f (numericTerms n bs) =
      ((List.range N).map (fun i => (event i).value n f)).sum := by
  rw [numeric_eval]
  exact ((HardinMask.cert bits len).map _).sum_eq.symm

end HistAudit
#print axioms HistAudit.numeric_sound

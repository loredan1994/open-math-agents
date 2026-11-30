import HistAudit
namespace HistAudit

theorem collect_append {event : ℕ → Atom} {k : ℕ} (xs ys : List ℕ) {a b c d e f : ℕ}
    (hx : collect event k xs=some (a,b,c)) (hy : collect event k ys=some (d,e,f)) :
    collect event k (xs++ys)=some (a+d,b+e,c+f) := by
  induction xs generalizing a b c with
  | nil =>
    simp only [collect,Option.some.injEq,Prod.mk.injEq] at hx
    obtain ⟨rfl,rfl,rfl⟩ := hx
    simpa using hy
  | cons i xs ih =>
    by_cases hk : (event i).tag=k
    · cases he : collect event k xs with
      | none => simp [collect,hk,he] at hx
      | some t =>
        obtain ⟨u,v,w⟩ := t
        simp [collect,hk,he] at hx
        obtain ⟨rfl,rfl,rfl⟩ := hx
        simp [collect,hk,ih he,add_assoc]
    · simp [collect,hk] at hx

end HistAudit
#print axioms HistAudit.collect_append

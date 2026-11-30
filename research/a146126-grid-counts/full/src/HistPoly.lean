import HistFromTags

/-! Encode the quadratic in n−13 carried by each geometric signature. -/
namespace HardinSingle

def midFlag (i : Fin 5) : ℕ := if i.val=2 then 1 else 0

theorem count_linear {n w : ℕ} (large : 13 ≤ n) (small : w+5 ≤ 13) (i : Fin 5) :
    sampleCount n w i = sampleCount 13 w i + (n-13)*midFlag i := by
  by_cases h : i.val=2 <;> simp [sampleCount,midFlag,h] <;> omega

def polyFun (n : ℕ) (f : ℕ → ℤ) (v : ℕ) : ℤ := ((n-13 : ℕ) : ℤ)^(v%3) * f (v/3)

def emitPoly (wx wy k : ℕ) (p : Fin 5 × Fin 5) : List HistFold.Term :=
  if k=0 then [] else
    let u := k-1
    let a := sampleCount 13 wx p.1
    let b := sampleCount 13 wy p.2
    let x := midFlag p.1
    let y := midFlag p.2
    [(3*u,(a*b : ℕ)),(3*u+1,(a*y+b*x : ℕ)),(3*u+2,(x*y : ℕ))]

def polynomial (wx wy : ℕ) (ks : List ℕ) : List HistFold.Term :=
  (List.zipWith (emitPoly wx wy) ks indices).flatten

theorem eval_emit {n wx wy k : ℕ} (p : Fin 5 × Fin 5) (hn : 13 ≤ n)
    (x : wx+5 ≤ 13) (y : wy+5 ≤ 13) (f : ℕ → ℤ) :
    HistFold.eval (polyFun n f) (emitPoly wx wy k p) =
      termAt f (termOf k (sampleCount n wx p.1 * sampleCount n wy p.2)) := by
  by_cases zero : k=0
  · simp [zero,emitPoly,HistFold.eval,termAt,termOf]
  have div (d : ℕ) (h : d<3) : (3*(k-1)+d)/3 = k-1 := by omega
  have mod (d : ℕ) (h : d<3) : (3*(k-1)+d)%3 = d := by omega
  have d0 : (3*(k-1))/3=k-1 := by omega
  have m0 : (3*(k-1))%3=0 := by omega
  simp only [emitPoly,termOf,zero,if_false,HistFold.eval,termAt,polyFun,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,mod 1 (by decide),mod 2 (by decide),div 1 (by decide),
    div 2 (by decide),d0,m0,pow_zero,pow_one,one_mul,add_zero,count_linear hn x,count_linear hn y,
    Nat.cast_mul,Nat.cast_add]
  ring

theorem polynomial_eval {n wx wy : ℕ} (ks : List ℕ) (hn : 13 ≤ n)
    (x : wx+5 ≤ 13) (y : wy+5 ≤ 13) (f : ℕ → ℤ) :
    HistFold.eval (polyFun n f) (polynomial wx wy ks) = HistFold.eval f (fromTags n wx wy ks) := by
  unfold fromTags polynomial
  generalize indices=ps
  induction ks generalizing ps with
  | nil => rfl
  | cons k ks ih =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      change HistFold.eval _ (emitPoly wx wy k p ++ _) = termAt f _ + HistFold.eval f _
      rw [HistFold.eval_append,ih,eval_emit p hn x y]

end HardinSingle
#print axioms HardinSingle.polynomial_eval

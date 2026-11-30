import ParityNumerator

/-! The rolling impulse from the normalized first-block prefix sums. -/
namespace HannaSomos.ParityImpulse
private theorem four : (4 : ZMod 4)=0 := by decide

theorem of_prefix {h : ℕ} (u G : ℕ → ZMod 4) (A : ZMod 4)
    (G0 : G 0=0) (uh : u h=0)
    (ex : ∀ s<h, u (h+s)=A+(∑ i ∈ Finset.range (h+s), u i)+G s) :
    ∀ s<h, u (h+s)=G s+G (s-1)+2*G (s-2) := by
  intro s
  induction s with
  | zero => intro _;simp [G0,uh]
  | succ s ih =>
    intro hs
    have prev := ex s (by omega)
    have now := ex (s+1) hs
    rw [show h+(s+1)=h+s+1 by omega,Finset.sum_range_succ] at now
    rw [show h+(s+1)=h+s+1 by omega,
      show s+1-1=s by omega,show s+1-2=s-1 by omega]
    linear_combination now-prev+2*(ih (by omega))+G (s-2)*four

/-- The normalized correction can be truncated after its first two dyadic
coefficients; this also covers the smallest positive correction index. -/
theorem geometric_correction (u : ℕ → ZMod 4) (s : ℕ) (hs : 0<s) :
    u s + ∑ i ∈ Finset.range (s+1), ((-1 : ZMod 4)*2^i*u (2*s-i)) =
        u s-u (2*s)-2*u (2*s-1) := by
  have e : s+1=2+(s-1) := by omega
  rw [e,Finset.sum_range_add]
  have pow0 (i : ℕ) : (2 : ZMod 4)^(2+i)=0 := by
    rw [pow_add,show (2 : ZMod 4)^2=0 by decide,zero_mul]
  simp [pow0,Finset.sum_range_succ]
  ring

#print axioms of_prefix
#print axioms geometric_correction
end HannaSomos.ParityImpulse

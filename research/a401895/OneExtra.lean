import NearWords
import DeepCert00

namespace ReversalSixes.Near
open ReversalSixes.Deep

abbrev base : ℕ := 1000000

def series (q : ℕ) := ∑ i ∈ Finset.range q, base^i
private theorem geom (q : ℕ) : 999999*series q+1=base^q := by
  induction q with
  | zero => simp [series]
  | succ q ih => simp only [series,Finset.sum_range_succ,pow_succ] at *; change _ = base^q * 1000000; omega

/-- A genuinely incomplete cut. The occupied positions are {0,q} and
{0,…,q−1,2q}; every position before r=2q+1 occurs once, and there is one
extra representation at 3q. Its contribution is invisible to the low test
and is small enough for the certified high-product interval. -/
theorem one_extra_equations {q : ℕ} (hq : 30 ≤ q) :
    let Q := base^q
    let P := base*Q^2
    let G := series q
    let δ := 2*base*999999*Q
    3*(777000*(Q^2+Q))*(858000*(base*Q*G+1))+2*P=2*P^2+δ ∧
    D*δ ≤ 2*P ∧
    3*(777*(1+Q))*(858*(G+Q^2))+2 ≡ 2*P [MOD P*D] := by
  dsimp only
  have g := geom q
  have hd : D=base^29 := by decide
  have big : base^29*999999 ≤ base^q := by
    calc
      _ ≤ base^29*base := Nat.mul_le_mul_left _ (by decide)
      _ = base^30 := rfl
      _ ≤ base^q := Nat.pow_le_pow_right (by decide) hq
  constructor
  · dsimp [base] at g ⊢
    linear_combination 2000000000000*(1000000:ℕ)^(2*q)*((1000000:ℕ)^q+1)*g
  constructor
  · rw [hd]; have b := Nat.mul_le_mul_left (2*base*base^q) big; nlinarith only [b]
  · have lo : 3*(777*(1+base^q))*(858*(series q+(base^q)^2))+2 = 2*(base*(base^q)^2)+2*999999*(base^q)^3 := by
      dsimp [base] at g ⊢; linear_combination 2*(1+(1000000:ℕ)^q)*g
    rw [lo]
    have pm : base*(base^q)^2*D = base^(2*q+30) := by rw [hd,←pow_mul,←pow_succ',←pow_add]; congr 1; omega
    have cube : (base^q)^3 = base^(q*3) := by rw [pow_mul]
    have dvd : (base*(base^q)^2*D) ∣ 2*999999*(base^q)^3 := by
      rw [pm,cube]; exact dvd_mul_of_dvd_right (pow_dvd_pow base (by omega)) _
    simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr dvd).add_left (2*(base*(base^q)^2))

/-- The named near-complete family cannot support an exceptional fourth or later
block after a prefix with the first certified head. -/
theorem one_extra_cannot_depart {q : ℕ} (hq : 30 ≤ q) (a b u v : List ℕ)
    (len : a.length=b.length) (tl : u.length=v.length)
    (alen : a.length=6*(2*q+1)) (tail : 174≤u.length)
    (valid : ∀ d∈a++u,d<10) (valid' : ∀ d∈b++v,d<10)
    (rev : (a++u).reverse=b++v)
    (eqn : 3*high (a++u)*high (b++v)+2=2*(10^a.length*10^u.length)^2)
    (hx : high a=777000*((base^q)^2+base^q))
    (hy : high b=858000*(base*base^q*series q+1))
    (lx : low a=777*(1+base^q))
    (ly : low b=858*(series q+(base^q)^2))
    (headX : high (a.take 174)=h0.x) (headY : high (b.take 174)=h0.y)
    (lastX : low (a.take 174)=h0.revX) (lastY : low (b.take 174)=h0.revY) :
    exceptional (digitsAt u v 6) ≠ true := by
  intro bad
  have p : 10^a.length=base*(base^q)^2 := by
    rw [alen,pow_mul]
    change base^(2*q+1)=_
    rw [pow_succ', ← pow_mul, Nat.mul_comm q 2]
  obtain ⟨hi,er,lo⟩ := one_extra_equations hq
  apply no0
  apply trace_of_near_exception h0 (2*base*999999*base^q) a b u v len tl (by omega) tail valid valid' rev eqn
  · simpa only [hx,hy,p] using hi
  · simpa only [p] using er
  · simpa only [lx,ly,p] using lo
  · exact headX
  · exact headY
  · exact lastX
  · exact lastY
  · exact bad

#print axioms one_extra_cannot_depart
#print axioms one_extra_equations
end ReversalSixes.Near

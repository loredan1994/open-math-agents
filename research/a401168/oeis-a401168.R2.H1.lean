import OMAReductions.R_oeis_a401168_R2

-- uses note #565338
-- uses note #675353
-- uses note #676561
-- Original interval argument and the finite hypothesis: ordinarybob (PR 150811).
-- This file certifies the numerical enclosure and continued-fraction prefix in Lean.


namespace A401168Certificate
open Real Finset

/-- Fixed-point sum of the first n terms of the atanh expansion, with the
factor 1/sqrt(3) kept outside and each division rounded down. -/
def fixedSum (D : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => fixedSum D n + D / ((2*n+1)*3^n)

private noncomputable def series (n : ℕ) : ℝ :=
  ∑ i ∈ range n, 1/(((2*i+1:ℕ):ℝ)*3^i)

private theorem rounded (D n : ℕ) : (fixedSum D n:ℝ) ≤ D * series n ∧
    D * series n ≤ (fixedSum D n:ℝ) + n := by
  induction n with
  | zero => simp [fixedSum,series]
  | succ n ih =>
    let m := (2*n+1)*3^n
    have hm : 0 < m := by dsimp [m]; positivity
    have hl : (D / m)*m ≤ D := Nat.div_mul_le_self _ _
    have hu : D < (D / m+1)*m := by simpa only [Nat.mul_comm m] using Nat.lt_mul_div_succ D hm
    have mp : 0 < (m:ℝ) := by exact_mod_cast hm
    have lo : (↑(D/m):ℝ) ≤ (D:ℝ)/m := (le_div_iff₀ mp).mpr (by exact_mod_cast hl)
    have up : (D:ℝ)/m ≤ (↑(D/m):ℝ)+1 := (div_le_iff₀ mp).mpr (by exact_mod_cast hu.le)
    have eq : series (n+1) = series n + 1/(m:ℝ) := by simp [series,m,Finset.sum_range_succ]
    rw [eq,mul_add,fixedSum]
    change (↑(fixedSum D n + D/m):ℝ) ≤ _ ∧ _ ≤ (↑(fixedSum D n + D/m):ℝ) + ↑(n+1)
    push_cast
    rw [mul_one_div]
    constructor <;> linarith [ih.1,ih.2]

private theorem analytic (n : ℕ) :
    let x := sqrt 3 / 3
    x*series n ≤ log (2+sqrt 3)/2 ∧
      log (2+sqrt 3)/2 ≤ x*(series n + 3/(2*3^n)) := by
  let x := sqrt 3/3
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))
  have hn := Real.sqrt_nonneg (3:ℝ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x < 1 := by dsimp [x]; nlinarith
  have sq : x^2 = 1/3 := by dsimp [x]; nlinarith
  have id : (1+x)/(1-x) = 2+sqrt 3 := by
    apply (div_eq_iff (by linarith : 1-x≠0)).mpr
    dsimp [x]; nlinarith
  have pw (k : ℕ) : x^(2*k+1) = x/3^k := by rw [pow_succ,pow_mul,sq,div_pow,one_pow]; ring
  have sums : (∑ i ∈ range n, x^(2*i+1)/(2*(i:ℝ)+1))=x*series n := by
    simp only [series,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pw]
    push_cast
    field_simp
  have lo := Real.sum_range_le_log_div hx hx' n
  have hi := Real.log_div_le_sum_range_add hx hx' n
  rw [id,sums] at lo hi
  rw [pw,sq] at hi
  change x*series n ≤ _ ∧ _ ≤ x*_
  constructor
  · linarith
  · convert hi using 1 <;> ring

theorem enclosure (D n w : ℕ) (hD : 0<D) (tail : D ≤ 3^n)
    (below : 3*w^2 ≤ D^2) (above : D^2 ≤ 3*(w+1)^2) :
    ((w*fixedSum D n:ℕ):ℝ)/D^2 ≤ log (2+sqrt 3)/2 ∧
    log (2+sqrt 3)/2 ≤ (((w+1)*(fixedSum D n+n+2):ℕ):ℝ)/D^2 := by
  let x := sqrt 3 / 3
  have dp : 0 < (D:ℝ) := by exact_mod_cast hD
  have rp : 0 < (3:ℝ)^n := by positivity
  have xx : x^2=1/3 := by dsimp [x]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  have xp : 0 ≤ x := by dsimp [x]; positivity
  have xpD : 0 ≤ x*D := by positivity
  have lo : (w:ℝ) ≤ x*D := by
    have h : 3*(w:ℝ)^2 ≤ D^2 := by exact_mod_cast below
    nlinarith [show (x*(D:ℝ))^2 = (D:ℝ)^2/3 by rw [mul_pow,xx]; ring]
  have hi : x*D ≤ (w:ℝ)+1 := by
    have h : (D:ℝ)^2 ≤ 3*((w:ℝ)+1)^2 := by exact_mod_cast above
    nlinarith [sq_nonneg ((w:ℝ)+1),show (x*(D:ℝ))^2 = (D:ℝ)^2/3 by rw [mul_pow,xx]; ring,
      show 0 ≤ (w:ℝ) by positivity]
  obtain ⟨ra,rb⟩ := rounded D n
  obtain ⟨aa,ab⟩ := analytic n
  change x*series n ≤ _ at aa
  change _ ≤ x*(series n+_) at ab
  have dt : (D:ℝ) ≤ 3^n := by exact_mod_cast tail
  have tbound : (D:ℝ)*(3/(2*3^n)) ≤ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
  have ss : 0 ≤ series n := by unfold series; positivity
  have growth := mul_le_mul lo ra (by positivity : 0 ≤ (fixedSum D n:ℝ)) xpD
  have total : (D:ℝ)*(series n+3/(2*3^n)) ≤ (fixedSum D n:ℝ)+n+2 := by linarith
  have upper := mul_le_mul hi total (by positivity : 0 ≤ (D:ℝ)*(series n+3/(2*3^n))) (by positivity)
  push_cast
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right aa (sq_nonneg (D:ℝ))]
  · apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right ab (sq_nonneg (D:ℝ))]
end A401168Certificate


namespace A401168Certificate
/-- Each listed digit holds throughout the rational interval. Both
endpoints avoid the pole before the next continued-fraction step. -/
def checks : List ℕ → ℚ → ℚ → Bool
  | [], _, _ => true
  | a::ds, l, u =>
    decide ((a:ℚ)<l ∧ u<a+1) &&
      checks ds (u-(a:ℚ))⁻¹ (l-(a:ℚ))⁻¹

/-- Convergent read directly from the certified digits. -/
def readConv : List ℕ → ℕ → ℚ
  | [], _ => 0
  | a::_, 0 => a
  | a::ds, n+1 => a + (readConv ds n)⁻¹

theorem checks_sound {ds : List ℕ} {l u : ℚ} {x : ℝ}
    (ck : checks ds l u = true) (lo : (l:ℝ) ≤ x) (hi : x ≤ (u:ℝ))
    (n : ℕ) (hn : n < ds.length) :
    x.convergent n = readConv ds n := by
  induction ds generalizing l u x n with
  | nil => simp at hn
  | cons a ds ih =>
    simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at ck
    obtain ⟨⟨hal,hua⟩,next⟩ := ck
    have al : (a:ℝ)<l := by exact_mod_cast hal
    have ua : (u:ℝ)<(a:ℝ)+1 := by exact_mod_cast hua
    have fl : ⌊x⌋=(a:ℤ) := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    cases n with
    | zero => simp [Real.convergent_zero,fl,readConv]
    | succ n =>
      rw [Real.convergent_succ,readConv,fl]
      congr 1
      congr 1
      apply ih next _ _ n (by simpa using hn)
      · simp only [Rat.cast_inv,Rat.cast_sub,Rat.cast_natCast,Int.fract,fl,Int.cast_natCast]
        apply inv_anti₀ (by linarith)
        linarith
      · simp only [Rat.cast_inv,Rat.cast_sub,Rat.cast_natCast,Int.fract,fl,Int.cast_natCast]
        apply inv_anti₀ (by linarith)
        linarith
end A401168Certificate

namespace A401168Certificate
def denominator : ℕ := 2410312426921032588580116606028314112912093247945688951359675039065257391591803200669085024107346049663448766280888004787862416978794958324969612987890774651455213339381625224770782077917681499676845543137387820057597345857904599109461387122099507964997815641342300677629473355281617428411794163967785870370368969109221591943054232011562758450080579587850900993714892283476646631181515063804873375182260506246992837898705971012525843324401232986857004760339316736
def loN : ℕ := 1587139992344837020713530452879543674554390034602496755760020983212632783364952373819065619907426159918197097049261970776558912511333186862278479575691891461126922444140551694159208855510790264417420645048241410043967613564361982515918941875939782977677433305964307431741559793207603059130379121898988198751525388249265467007692059299428936496835260032641252928497015058243461434577019629979485009529408617112280026865493394897614938274171989703085423827213290414
def hiN : ℕ := 1587139992344837020713530452879543674554390034602496755760020983212632783364952373819065619907426159918197097049261970776558912511333186862278479575691891461126922444140551694159208855510790264417420645048241410043967613564361982515918941875939782977677433305964307431741559793207603059130379121898988198751525388249265467007692059299428936496835260032641252928497015058243461434577019629979485009529408617112280026865493394897614938274171989703085423827213290977
def loQ : ℚ := (loN:ℚ)/denominator
def hiQ : ℚ := (hiN:ℚ)/denominator
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def digits : List ℕ := [0, 1, 1, 1, 12, 1, 9, 2, 1, 1, 6, 1, 1, 4, 1, 1, 5, 4, 1, 11, 8, 2, 19, 1, 2, 4, 1, 2, 1, 1, 13, 2, 1, 6, 5, 1, 3, 9, 3, 3, 1, 2, 1, 2, 10, 1, 1, 2, 1, 1, 2, 7, 8, 1, 3, 1, 1, 7, 22, 1, 12, 1, 3, 1, 2, 1, 2, 33, 1, 1, 3, 1, 1, 1, 2, 3434, 37, 1, 10, 2, 1, 6, 1, 4, 1, 5, 1, 1, 1, 2, 2, 8, 1, 6, 2, 4, 2, 30, 2, 1, 1, 3, 3, 1, 11, 1, 1, 1, 4, 11, 2, 1, 9, 1, 1, 3, 2, 24, 1, 10, 1, 3, 2, 1, 4, 2, 3, 5, 4, 7, 1, 1, 1, 3, 3, 1, 2, 4, 11, 1, 43, 2, 3, 1, 2, 3, 1, 1, 1, 2, 1, 3, 1, 2, 1, 2, 1, 2, 3, 77, 1, 4, 1, 5, 1, 2, 7, 3, 1, 8, 1, 5, 1, 1, 1, 1, 36, 3, 2, 1, 1, 1, 4, 7, 1, 1, 99, 2, 2, 2, 1, 1, 1, 43, 4, 2, 1, 6, 4, 18, 1, 1, 3, 1, 1, 18, 2, 3, 1, 5, 3, 3, 1, 4, 2, 1, 2, 1, 1, 1, 2, 1, 1, 4, 1, 2, 8, 1, 2, 1, 2, 23, 1, 3, 2, 2, 1, 1, 1, 5, 1, 9, 2, 3, 6, 1, 26, 2, 3, 1, 2, 2, 1, 2, 1, 3, 7, 1, 15, 1, 1, 5, 1, 309, 2, 2, 4, 6, 1, 2, 1, 2, 1, 30, 50, 1, 1, 2, 22, 1, 5, 1, 2, 21, 2, 6, 1, 3, 11, 2, 13, 6, 2, 10, 1, 8, 1, 1, 2, 1, 22, 2, 10, 1, 209, 3, 1, 12, 1, 21, 5, 2, 2, 1, 1, 3, 2, 7, 1, 9, 2, 1, 1, 1, 2, 1, 1, 2, 1, 1, 1, 2, 1, 4, 1, 40, 64, 2, 11, 1, 7, 3, 78, 1, 1, 3, 5, 16, 2, 2, 2, 43, 5, 2, 25, 1, 36, 2, 1, 5, 2, 5, 2, 24, 3, 2, 4, 5, 171, 1, 4, 3, 2, 16, 1, 1, 2, 16, 6, 2, 32, 4, 1, 1, 2, 44, 1, 2, 3, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def bounds : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 30, 1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2, 1, 3, 1, 2, 1, 2, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 5, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1, 1, 1, 2, 1, 3, 1, 1, 1, 1, 1, 3, 1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 3, 1, 2, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 9, 1, 1, 1, 2, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 2, 1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 3, 1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 3, 1, 1, 1, 2, 1, 1, 1, 1, 1, 3, 1, 1, 1, 3, 1, 1, 1, 2, 1, 1, 1, 4, 1, 1, 1, 3, 1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem measured : (loQ:ℝ) ≤ Real.log (2+Real.sqrt 3)/2 ∧
    Real.log (2+Real.sqrt 3)/2 ≤ (hiQ:ℝ) := by
  let D := denominator
  let w : ℕ := 1391594528513958343435299255615773653282385334482469740855504100349998254945506335668627996230352920593844654500824486213794165368616222648167029834873078241502141629498237516188635168156657455492761710653849284347449195308684066343261795613202821591116607938181227248657661939029475625671258777963824165299995335459697211645421752540051963022996172354904654551585423242867650379459403064401777686515444774939119923528929272962309486111324325763916233674539260156
  let T := fixedSum D 970
  have hD : 0<D := by decide
  have lower : loN*D ≤ w*T := by decide
  have upper : (w+1)*(T+970+2) ≤ hiN*D := by decide
  have hl : (loN:ℝ)*D ≤ (w:ℝ)*T := by exact_mod_cast lower
  have hu : ((w:ℝ)+1)*(T+970+2) ≤ (hiN:ℝ)*D := by exact_mod_cast upper
  obtain ⟨el,eu⟩ := enclosure D 970 w hD (by decide) (by decide) (by decide)
  have dp : 0 < (D:ℝ) := by exact_mod_cast hD
  unfold loQ hiQ
  rw [Rat.cast_div,Rat.cast_div]
  change (loN:ℝ)/D ≤ _ ∧ _ ≤ (hiN:ℝ)/D
  push_cast at el eu
  change (w:ℝ)*T/D^2 ≤ _ at el
  change _ ≤ ((w:ℝ)+1)*(T+970+2)/D^2 at eu
  constructor
  · apply le_trans _ el
    rw [pow_two, ← div_div]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ dp).mpr hl) dp.le
  · apply le_trans eu
    rw [pow_two, ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ dp).mpr hu) dp.le
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem certified_prefix : checks digits loQ hiQ = true := by decide +kernel
end A401168Certificate

namespace A401168Certificate

def excluded (s : ℕ) : Bool :=
  decide (s < 9 ∨ s%2=0 ∨ s.sqrt^2 ≠ s)

def validScale (l u r : ℚ) (B : ℕ) : Bool :=
  decide (u < r) ||
    (decide (0 < B ∧ 1 / (4*((r.den*B:ℕ):ℚ)^2) ≤ l-r) &&
    (List.range B).all (fun j => excluded (r.den*j)))

theorem validScale_sound {l u r : ℚ} {B : ℕ} {α : ℝ}
    (check : validScale l u r B = true) (hl : (l:ℝ) ≤ α) (hu : α ≤ (u:ℝ))
    (n : ℕ) (hn : 0<n) (hr : (r:ℝ) ≤ α) (factor : r.den ∣ (2*n+1)^2) :
    1/(4*(((2*n+1)^2:ℕ):ℝ)^2) ≤ α-r := by
  simp only [validScale,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at check
  rcases check with upper | ⟨⟨hB,hgap⟩,small⟩
  · have : (u:ℝ) < r := by exact_mod_cast upper
    linarith
  obtain ⟨j,hj⟩ := factor
  have hlarge : B ≤ j := by
    by_contra! h
    have no := small j (List.mem_range.mpr h)
    simp only [excluded,decide_eq_true_eq,← hj] at no
    have root : Nat.sqrt ((2*n+1)^2)=2*n+1 := by simp
    rcases no with no|no|no
    · nlinarith
    · have rem : (2*n+1)^2%2=1 := by rw [Nat.pow_mod]; simp
      omega
    · exact no (by rw [root])
  have leq : r.den * B ≤ (2*n+1)^2 := hj ▸ Nat.mul_le_mul_left _ hlarge
  have hpos : 0 < r.den * B := Nat.mul_pos r.den_pos hB
  have hpos' : 0 < (↑(r.den*B):ℝ) := by exact_mod_cast hpos
  have leval : (↑(r.den*B):ℝ) ≤ (((2*n+1)^2:ℕ):ℝ) := by exact_mod_cast leq
  have ratbound : 1/(4*(↑(r.den*B):ℝ)^2) ≤ (l:ℝ)-(r:ℝ) := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hgap
    push_cast at hh
    push_cast
    exact hh
  calc
    1/(4*(((2*n+1)^2:ℕ):ℝ)^2) ≤ 1/(4*(↑(r.den*B):ℝ)^2) := by gcongr
    _ ≤ _ := by linarith

end A401168Certificate

namespace A401168Certificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tested : (List.range 390).all (fun i =>
    validScale loQ hiQ (readConv digits i) (bounds[i]?.getD 1)) = true := by decide +kernel

/- The finite hypothesis of ordinarybob's reduction PR 150811, with the
enclosure and all continued-fraction and square tests checked by the kernel. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem finite_part :
    let alpha := Real.log (2+Real.sqrt 3)/2
    ∀ index : ℕ, index < 390 → ∀ n : ℕ, 0 < n →
      let frac := alpha.convergent index
      let square := (2*n+1)^2
      (frac:ℝ) ≤ alpha → frac.den ∣ square →
        1/(4*(square:ℝ)^2) ≤ alpha-frac := by
  intro alpha i hi n hn r s hr hd
  have it : i < digits.length := by
    have size : digits.length=390 := by decide
    omega
  have eq : r=readConv digits i :=
    checks_sound certified_prefix measured.1 measured.2 i it
  have good := (List.all_eq_true.mp tested) i (List.mem_range.mpr hi)
  rw [← eq] at good
  exact validScale_sound good measured.1 measured.2 n hn hr hd

end A401168Certificate

theorem OMA.solution : OMA.R_oeis_a401168_R2.H1 := A401168Certificate.finite_part

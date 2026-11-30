import OMAReductions.R_oeis_a401168_R2
set_option exponentiation.threshold 8000
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000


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
    <;> ring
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
def denominator : ℕ := 2^1536
def loN : ℕ := 1587139992344837020713530452879543674554390034602496755760020983212632783364952373819065619907426159918197097049261970776558912511333186862278479575691891461126922444140551694159208855510790264417420645048241410043967613564361982515918941875939782977677433305964307431741559793207603059130379121898988198751525388249265467007692059299428936496835260032641252928497015058243461434577019629979485009529408617112280026865493394897614938274171989703085423827213290414
def hiN : ℕ := 1587139992344837020713530452879543674554390034602496755760020983212632783364952373819065619907426159918197097049261970776558912511333186862278479575691891461126922444140551694159208855510790264417420645048241410043967613564361982515918941875939782977677433305964307431741559793207603059130379121898988198751525388249265467007692059299428936496835260032641252928497015058243461434577019629979485009529408617112280026865493394897614938274171989703085423827213290977
def loQ : ℚ := (loN:ℚ)/denominator
def hiQ : ℚ := (hiN:ℚ)/denominator
def digits : List ℕ := [0, 1, 1, 1, 12, 1, 9, 2, 1, 1, 6, 1, 1, 4, 1, 1, 5, 4, 1, 11, 8, 2, 19, 1, 2, 4, 1, 2, 1, 1, 13, 2, 1, 6, 5, 1, 3, 9, 3, 3, 1, 2, 1, 2, 10, 1, 1, 2, 1, 1, 2, 7, 8, 1, 3, 1, 1, 7, 22, 1, 12, 1, 3, 1, 2, 1, 2, 33, 1, 1, 3, 1, 1, 1, 2, 3434, 37, 1, 10, 2, 1, 6, 1, 4, 1, 5, 1, 1, 1, 2, 2, 8, 1, 6, 2, 4, 2, 30, 2, 1, 1, 3, 3, 1, 11, 1, 1, 1, 4, 11, 2, 1, 9, 1, 1, 3, 2, 24, 1, 10, 1, 3, 2, 1, 4, 2, 3, 5, 4, 7, 1, 1, 1, 3, 3, 1, 2, 4, 11, 1, 43, 2, 3, 1, 2, 3, 1, 1, 1, 2, 1, 3, 1, 2, 1, 2, 1, 2, 3, 77, 1, 4, 1, 5, 1, 2, 7, 3, 1, 8, 1, 5, 1, 1, 1, 1, 36, 3, 2, 1, 1, 1, 4, 7, 1, 1, 99, 2, 2, 2, 1, 1, 1, 43, 4, 2, 1, 6, 4, 18, 1, 1, 3, 1, 1, 18, 2, 3, 1, 5, 3, 3, 1, 4, 2, 1, 2, 1, 1, 1, 2, 1, 1, 4, 1, 2, 8, 1, 2, 1, 2, 23, 1, 3, 2, 2, 1, 1, 1, 5, 1, 9, 2, 3, 6, 1, 26, 2, 3, 1, 2, 2, 1, 2, 1, 3, 7, 1, 15, 1, 1, 5, 1, 309, 2, 2, 4, 6, 1, 2, 1, 2, 1, 30, 50, 1, 1, 2, 22, 1, 5, 1, 2, 21, 2, 6, 1, 3, 11, 2, 13, 6, 2, 10, 1, 8, 1, 1, 2, 1, 22, 2, 10, 1, 209, 3, 1, 12, 1, 21, 5, 2, 2, 1, 1, 3, 2, 7, 1, 9, 2, 1, 1, 1, 2, 1, 1, 2, 1, 1, 1, 2, 1, 4, 1, 40, 64, 2, 11, 1, 7, 3, 78, 1, 1, 3, 5, 16, 2, 2, 2, 43, 5, 2, 25, 1, 36, 2, 1, 5, 2, 5, 2, 24, 3, 2, 4, 5, 171, 1, 4, 3, 2, 16, 1, 1, 2, 16, 6, 2, 32, 4, 1, 1, 2, 44, 1, 2, 3, 23]
def bounds : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 30, 1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2, 1, 3, 1, 2, 1, 2, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 5, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1, 1, 1, 2, 1, 3, 1, 1, 1, 1, 1, 3, 1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 3, 1, 2, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 9, 1, 1, 1, 2, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 2, 1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 3, 1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 3, 1, 1, 1, 2, 1, 1, 1, 1, 1, 3, 1, 1, 1, 3, 1, 1, 1, 2, 1, 1, 1, 4, 1, 1, 1, 3, 1]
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
end A401168Certificate

namespace A401168Certificate

/-- This works directly with the denominator of a possibly unreduced fraction,
which in the application is an odd square. -/
theorem between_neighbors (a b c d k s : ℕ) (det : b*c=a*d+1)
    (left : a*s < k*b) (right : k*d < c*s) : b+d ≤ s := by
  have l : a*s+1≤k*b := left
  have r : k*d+1≤c*s := right
  have eq : b*c*s=(a*d+1)*s := congrArg (· * s) det
  nlinarith only [Nat.mul_le_mul_right d l,Nat.mul_le_mul_left b r,eq]

/-- A fraction strictly to the left of a Farey endpoint is far enough below
alpha as soon as four times its denominator is at least the endpoint denominator. -/
theorem left_safe (a b k s : ℕ) (α : ℝ) (bpos : 0<b) (spos : 0<s)
    (lo : (a:ℝ)/b≤α) (left : k*b < a*s) (size : b≤4*s) :
    1/(4*(s:ℝ)^2) ≤ α-(k:ℝ)/s := by
  suffices 1/(4*(s:ℝ)^2) ≤ (a:ℝ)/b-(k:ℝ)/s by linarith
  have bp : (0:ℝ)<b := by exact_mod_cast bpos
  have sp : (0:ℝ)<s := by exact_mod_cast spos
  have delta : (k:ℝ)*b+1≤a*s := by exact_mod_cast (show k*b+1≤a*s from left)
  have bound : (b:ℝ)≤4*s := by exact_mod_cast size
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right delta (by positivity : 0≤(4:ℝ)*s)]


/-- A search only continues into the half of a determinant-one interval
containing alpha. On a lower move, the discarded side and the midpoint
are handled by two explicit tests. -/
theorem lower_move {a b c d k s : ℕ} {α : ℝ} (det : b*c=a*d+1)
    (left : a*s < k*b) (right : k*d < c*s) (bp : 0 < b+d) (sp : 0 < s)
    (below : ((a+c:ℕ):ℝ)/(b+d:ℕ) ≤ α)
    (mid : k*(b+d)=(a+c)*s → 1/(4*(s:ℝ)^2) ≤ α-(k:ℝ)/s)
    (next : (a+c)*s < k*(b+d) → 1/(4*(s:ℝ)^2) ≤ α-(k:ℝ)/s) :
    1/(4*(s:ℝ)^2) ≤ α-(k:ℝ)/s := by
  rcases lt_trichotomy (k*(b+d)) ((a+c)*s) with h|h|h
  · exact left_safe (a+c) (b+d) k s α bp sp below h
      (by have := between_neighbors a b c d k s det left right; omega)
  · exact mid h
  · exact next h

theorem upper_move {a b c d k s : ℕ} {α : ℝ} (sp : 0 < s)
    (bp : 0 < b+d) (below : (k:ℝ)/s ≤ α)
    (above : α < ((a+c:ℕ):ℝ)/(b+d:ℕ)) : k*(b+d) < (a+c)*s := by
  have h := lt_of_le_of_lt below above
  have ps : 0 < (s:ℝ) := by exact_mod_cast sp
  have pb : 0 < ((b+d:ℕ):ℝ) := by exact_mod_cast bp
  exact_mod_cast (div_lt_div_iff₀ ps pb).mp h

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

/-- A step consumes either an upper jump (first component nonzero) or
a single lower mediant with certified scale cutoff (second component). -/
def pathTest (l u : ℚ) (Q : ℕ) : List (ℕ×ℕ) → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _,b,_,d => decide (Q < b+d)
  | (j,B)::path, a,b,c,d =>
    if j=0 then
      let m : ℚ := ((a+c:ℕ):ℚ)/(b+d:ℕ)
      decide (m≤l) && validScale l u m B && pathTest l u Q path (a+c) (b+d) c d
    else
      decide (u < ((c+j*a:ℕ):ℚ)/(d+j*b:ℕ)) && pathTest l u Q path a b (c+j*a) (d+j*b)

theorem path_sound {l u : ℚ} {α : ℝ} (hl : (l:ℝ)≤α) (hu : α≤(u:ℝ))
    {Q n k : ℕ} (hn : 0<n) (hQ : (2*n+1)^2≤Q)
    (hk : (k:ℝ)/(((2*n+1)^2:ℕ):ℝ) ≤ α) (path : List (ℕ×ℕ))
    (a b c d : ℕ) (ck : pathTest l u Q path a b c d=true)
    (det : b*c=a*d+1) (bp : 0<b) (dp : 0<d)
    (left : a*(2*n+1)^2 < k*b) (right : k*d < c*(2*n+1)^2) :
    1/(4*(((2*n+1)^2:ℕ):ℝ)^2) ≤ α-(k:ℝ)/(((2*n+1)^2:ℕ):ℝ) := by
  let s := (2*n+1)^2
  have sp : 0<s := by dsimp [s]; positivity
  change (k:ℝ)/(s:ℕ) ≤ α at hk
  change 1/(4*(s:ℝ)^2) ≤ α-(k:ℝ)/s
  induction path generalizing a b c d with
  | nil =>
    simp only [pathTest,decide_eq_true_eq] at ck
    have lb := between_neighbors _ _ _ _ _ _ det left right
    omega
  | cons v path ih =>
    obtain ⟨j,B⟩ := v
    by_cases zero : j=0
    · simp only [pathTest,if_pos zero,Bool.and_eq_true,decide_eq_true_eq] at ck
      obtain ⟨⟨hlo,cert⟩,rest⟩ := ck
      let m : ℚ := ((a+c:ℕ):ℚ)/(b+d:ℕ)
      have mlo : (m:ℝ) ≤ l := by exact_mod_cast hlo
      have castm : (m:ℝ) = ((a+c:ℕ):ℝ)/((b+d:ℕ):ℝ) := by simp [m]
      apply lower_move det left right (by omega) sp (castm ▸ mlo.trans hl)
      · intro eq
        have h : (k:ℚ)/(s:ℕ)=m := by
          apply (div_eq_div_iff (by positivity) (by positivity)).mpr
          exact_mod_cast eq
        have hd : m.den ∣ s := by
          rw [← h]
          apply Int.natCast_dvd_natCast.mp
          simpa [Rat.divInt_eq_div] using (Rat.den_dvd (k:ℤ) (s:ℤ))
        have realEq : (k:ℝ)/(s:ℕ)=(m:ℝ) := by rw [← h]; push_cast; rfl
        rw [realEq]
        exact validScale_sound cert hl hu n hn (mlo.trans hl) hd
      · intro deeper
        exact ih _ _ _ _ rest (by nlinarith only [det]) (by omega) dp deeper right
    · simp only [pathTest,if_neg zero,Bool.and_eq_true,decide_eq_true_eq] at ck
      obtain ⟨hup,rest⟩ := ck
      have pos : 0 < d+j*b := by omega
      have hb : (u:ℝ) < ((c+j*a:ℕ):ℝ)/((d+j*b:ℕ):ℝ) := by
        have H := (Rat.cast_lt (K := ℝ)).mpr hup
        simpa only [Rat.cast_div,Rat.cast_natCast] using H
      have r := (div_lt_div_iff₀ (show 0<(s:ℝ) by exact_mod_cast sp)
        (show 0<((d+j*b:ℕ):ℝ) by exact_mod_cast pos)).mp (hk.trans_lt (hu.trans_lt hb))
      apply ih _ _ _ _ rest (by nlinarith only [det]) bp pos left
      exact_mod_cast r
end A401168Certificate
namespace A401168Certificate
def decodePath : ℕ → ℕ → List (ℕ×ℕ)
  | 0,_ => []
  | n+1,w =>
    let e := w%65536
    (if e%2=0 then (e/2,0) else (0,e/2)) :: decodePath n (w/65536)
def route := decodePath 1682 0x3002e0007000300030004000300580009000300020003000800050003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000400030003000300030003000300200007000300020003002000070003000600030003000300030002000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000a00050003000300030004000300030003003000070003000a00050003000a0005000400030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300020003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000400030003000300030003005600090003000400030003002000070003000300030003000600030002000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000600030003000300030003000300030002000300030003000300030003000300030003000300030004000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300500009000800050004000300020003000400030002000300030002000300020003000300120005000e0005000300060005000200030003000400030003000300030003002a00070018000500060003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300020003000300030003000300030003000300030003000400030003000300030003000300030003000300030003000300030003000300030003000300030003000300030002000300030002000300100005001400050003000c000500030003000300030003000300030003000300030003000300040003000300030003000300030003000300030003000300060003000c00050003002a000700030002000300030003000300030002000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300040003000200030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003003c00070004000300040003000c0005000300030003000400030003026a0013000a000500020003000300030003000300030003000300030003000300030003000300030002000300030003000300030003000300060003000400030004000300030002000300030003000400030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000200030003000300030003000300060003000300120005000a00050002000300040003000300060005002e00070003000200030003000200030003000300030003000300030003000400030008000500020003000300020003000200030003000200030003000800050006000500030003000a00050006000500030024000700020003000300030002000300240007000300030003000c0005000400030003000300030056000900020003000400030003000400030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300020003000e00050003000300030002000300020003000300060003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030002000300020003000a0005001000050006000500030003000300030003000300040003000a000500080005009a000b0003000300040003000400030004000300060005000400030002000300060003000300020003000300030004000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300020003000300030003000300030003000300030003000300080005000300020003000300030006000300020003000e0005000300030003000a0005000300030004000300030003000300020003000300060005001400050030000700030006000500020003000300030003000300030003000300030002000300030016000500030003000300020003000200030003000300030003000300030003000300030003000200030003000300060003000200030003003c00070003000800050003000c00050010000500030004000300020003000a000500080005000c000500040003000300030003000300030003000300030003000200030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300031ad4003d0003000200030002000300030003000200030042000700030002000300030002000300030003000200030003000300030003000300030003000300030003000300020003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000e00050002000300030003000200030003000300030003000300030003000e00050003000200030004000300020003000300030003000300030003000300030003000400030004000300060005000300030012000500030003000200030003000300030003000c0005000400030003000300030003000300030003000300030003000300030002000300040003000800050003000200030003000300030003000300030003000300030003000300030003000300030003000300030004000300030003000300030003000300030016000500080005000300030003000300020003000800050002000300030003000300030003000200030004000300030003000300030003000300030003000200030003000300030003000300030003000300030003000300020003

def ceiling : ℕ := (2*10^100+1)^2
theorem checked_path : pathTest loQ hiQ ceiling route 0 1 1 1=true := by decide +kernel

theorem bounded_gap (n k : ℕ) (hn : 0<n) (upper : n ≤ 10^100) (kp : 0<k)
    (below : (k:ℝ)/(((2*n+1)^2:ℕ):ℝ) ≤ Real.log (2+Real.sqrt 3)/2) :
    1/(4*(((2*n+1)^2:ℕ):ℝ)^2) ≤ Real.log (2+Real.sqrt 3)/2-(k:ℝ)/(((2*n+1)^2:ℕ):ℝ) := by
  have small : hiQ < 1 := by decide +kernel
  have aa : Real.log (2+Real.sqrt 3)/2 < 1 :=
    measured.2.trans_lt (by exact_mod_cast small)
  have sp : (0:ℝ)<(((2*n+1)^2:ℕ):ℝ) := by positivity
  have right := (div_lt_iff₀ sp).mp (below.trans_lt aa)
  have rk : k < (2*n+1)^2 := by exact_mod_cast (by simpa using right : (k:ℝ) < (((2*n+1)^2:ℕ):ℝ))
  have cap : (2*n+1)^2 ≤ ceiling := by unfold ceiling; gcongr
  exact path_sound measured.1 measured.2 hn cap below route 0 1 1 1 checked_path
    (by decide) (by decide) (by decide) (by simpa using kp) (by simpa using rk)
#print axioms bounded_gap
end A401168Certificate

namespace A401168Bounded
open Real OMA.S_oeis_a401168 OMA.R_oeis_a401168_R2
/-- Bounded form of Scott M. Foltz's conjecture. Analytic conversion from
the quarter-width strip follows ordinarybob's proof in PR 150811. -/
theorem main (n : ℕ) (nPos : 0<n) (nMax : n ≤ 10^100) :
    IsLeast {k : ℕ | 2 * x n ^ k / (1 + x n ^ (2*k)) < 1/2}
      (⌊Real.log (2+Real.sqrt 3)*(2*(n:ℝ)^2+2*n+1/2)⌋₊+1) := by
  classical
  let square (index : ℕ) := (2 * index + 1) ^ 2
  let base := square n
  let alpha := log (2 + sqrt 3) / 2
  let scale (value : ℝ) := value / 2 * log ((value + 1) / (value - 1))
  have nine (index : ℕ) (pos : 0 < index) : 9 ≤ square index := by
    dsimp [square]; have large : 3 ≤ 2 * index + 1 := by omega
    exact pow_le_pow_left' large 2
  have big : (9 : ℝ) ≤ base := by exact_mod_cast nine n nPos
  have above : (1 : ℝ) < base := by linarith
  have basePos : (0 : ℝ) < base := by linarith
  have alphaPos : 0 < alpha := by dsimp [alpha]; apply div_pos (log_pos _) (by norm_num); linarith [sqrt_nonneg 3]
  have alphaBound : alpha < 7 / 10 := by
    have short : sqrt (3 : ℝ) < 2 := by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have limit := log_lt_log (by positivity : 0 < 2 + sqrt 3) (by linarith : 2 + sqrt 3 < 4)
    rw [log_four_eq] at limit
    dsimp [alpha]; linarith [log_two_lt_d9]
  have model : x n = ((base : ℝ) - 1) / ((base : ℝ) + 1) := by
    dsimp [x, base, square]; push_cast
    field_simp; ring
  have criterion (exponent : ℕ) :
      2 * x n ^ exponent / (1 + x n ^ (2 * exponent)) < 1 / 2 ↔
      alpha < ((exponent : ℝ) / base) * scale base := by
    rw [model]; exact test_iff above exponent
  have predicted : log (2 + sqrt 3) * (2 * (n : ℝ) ^ 2 + 2 * n + 1 / 2) = alpha * base := by
    dsimp [alpha, base, square]; push_cast; ring
  rw [predicted]
  constructor
  · apply (criterion _).mpr
    have rate : alpha < ((⌊alpha * base⌋₊ + 1 : ℕ) : ℝ) / base := by
      apply (lt_div_iff₀ basePos).mpr
      push_cast; exact Nat.lt_floor_add_one _
    have scaleLow : 1 ≤ scale base := (scale_bounds above).1
    exact rate.trans_le (le_mul_of_one_le_right (by positivity) scaleLow)
  · intro exponent accepted
    by_contra! early
    have cap : exponent ≤ ⌊alpha * base⌋₊ := by omega
    let frac : ℚ := (exponent : ℚ) / base
    have fracCast : (frac : ℝ) = (exponent : ℝ) / base := by simp [frac]
    have fracNonneg : 0 ≤ (frac : ℝ) := by rw [fracCast]; positivity
    have fracBelow : (frac : ℝ) ≤ alpha := by
      rw [fracCast, div_le_iff₀ basePos]
      exact (Nat.cast_le.mpr cap).trans (Nat.floor_le (by positivity))
    have crosses : alpha < (frac : ℝ) * scale base := by rw [fracCast]; exact (criterion exponent).mp accepted
    have strip := quarter_strip big alphaBound fracNonneg fracBelow crosses

    have ep : 0 < exponent := by
      by_contra! h
      have eq : exponent=0 := by omega
      subst exponent
      norm_num at accepted
    have bg := A401168Certificate.bounded_gap n exponent nPos nMax ep (fracCast ▸ fracBelow)
    rw [fracCast] at strip
    exact (not_lt_of_ge bg) strip
#print axioms main
end A401168Bounded

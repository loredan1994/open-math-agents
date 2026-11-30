import SmallCore

/-! The two-ended tests and forced digit are adapted from the open proof
by yantisj2 (#116127) and the subsequent first-departure analysis. -/
namespace ReversalSixes.SmallCuts

private def checkEnd (B : ℕ) (e : Ends) : Bool :=
  decide (3*e.x*e.y < 2*B^2 ∧ 2*B^2 ≤ 3*(e.x+1)*(e.y+1) ∧
    (3*e.revX*e.revY+2)%B = 0)

private theorem ends (s : List ℕ) (small : ∀ x ∈ s, x < 10) (k : ℕ) (hk : k ≤ s.length) :
    let a := Nat.ofDigits 10 (s.take k)
    let A := Nat.ofDigits 10 (s.take k).reverse
    let P := 10 ^ (s.length - k)
    Nat.ofDigits 10 s ≡ a [MOD 10^k] ∧
      A * P ≤ Nat.ofDigits 10 s.reverse ∧ Nat.ofDigits 10 s.reverse < (A+1)*P := by
  dsimp only
  let u := s.take k
  let v := s.drop k
  have hu : u.length = k := List.length_take_of_le hk
  have hv : v.length = s.length - k := List.length_drop
  have split : s = u ++ v := (List.take_append_drop k s).symm
  have forward := congrArg (Nat.ofDigits (10 : ℕ)) split
  rw [Nat.ofDigits_append, hu] at forward
  have backward := congrArg (fun w : List ℕ => Nat.ofDigits 10 w.reverse) split
  rw [List.reverse_append, Nat.ofDigits_append, List.length_reverse, hv] at backward
  have tail := Nat.ofDigits_lt_base_pow_length (b := 10) (l := v.reverse) (by decide)
    (fun x hx => small x (List.mem_of_mem_drop (List.mem_reverse.mp hx)))
  rw [List.length_reverse, hv] at tail
  constructor
  · change Nat.ofDigits 10 s % 10^k = Nat.ofDigits 10 u % 10^k
    rw [forward, Nat.add_mul_mod_self_left]
  · change Nat.ofDigits 10 u.reverse * _ ≤ _ ∧ _ < (Nat.ofDigits 10 u.reverse + 1) * _
    rw [backward, Nat.add_mul, one_mul, Nat.mul_comm (Nat.ofDigits 10 u.reverse)]
    omega

private theorem prefix_tests (B P x y u v a b : ℕ) (hp : 0 < P) (eqn : 3*x*y+2 = 2*(B*P)^2)
    (hx : u*P ≤ x) (hx' : x < (u+1)*P) (hy : v*P ≤ y) (hy' : y < (v+1)*P)
    (ha : y ≡ a [MOD B]) (hb : x ≡ b [MOD B]) :
    3*u*v < 2*B^2 ∧ 2*B^2 ≤ 3*(u+1)*(v+1) ∧ (3*a*b+2) % B = 0 := by
  have h₁ := Nat.mul_le_mul hx hy
  have h₂ := Nat.mul_lt_mul_of_lt_of_lt hx' hy'
  have lower : (3*u*v)*P^2 < (2*B^2)*P^2 := by nlinarith only [h₁, eqn]
  have upper : (2*B^2)*P^2 ≤ (3*(u+1)*(v+1))*P^2 := by nlinarith only [h₂, eqn]
  refine ⟨Nat.lt_of_mul_lt_mul_right lower, Nat.le_of_mul_le_mul_right upper (by positivity : 0 < P^2), ?_⟩
  have hc : 3*x*y+2 ≡ 3*a*b+2 [MOD B] := by
    simpa only [Nat.mul_right_comm 3 y x] using (((ha.mul_left 3).mul hb).add_right 2)
  rw [eqn] at hc
  apply Nat.mod_eq_zero_of_dvd
  apply Nat.modEq_zero_iff_dvd.mp
  apply hc.symm.trans
  apply Nat.modEq_zero_iff_dvd.mpr
  exact dvd_mul_of_dvd_right ((dvd_mul_right B P).trans (dvd_pow_self _ (by decide : 2 ≠ 0))) 2

private theorem prefix_extend (s : List ℕ) (k : ℕ) (hk : k < s.length) :
    Nat.ofDigits 10 (s.take (k+1)).reverse = 10*Nat.ofDigits 10 (s.take k).reverse + s[k] ∧
    Nat.ofDigits 10 (s.take (k+1)) = Nat.ofDigits 10 (s.take k) + 10^k*s[k] := by
  rw [List.take_succ_eq_append_getElem hk, List.reverse_append]
  constructor
  · simp [Nat.ofDigits_cons, Nat.add_comm]
  · rw [Nat.ofDigits_append, List.length_take_of_le hk.le, Nat.ofDigits_singleton]

private theorem forced_digit {B a b c d : ℕ} (hB : 0 < B) (h10 : 10 ∣ B)
    (ha : a % 10 = 7) (hb : b % 10 = 8) (hd : d < 10)
    (fine : (3*(a+B*c)*(b+B*d)+2) % (10*B) = 0) :
    d = (9*((3*a*b+2)/B+4*c)) % 10 := by
  let t := (3*a*b+2)/B
  have fine' : 10*B ∣ 3*(a+B*c)*(b+B*d)+2 := Nat.dvd_of_mod_eq_zero fine
  have expand : 3*(a+B*c)*(b+B*d)+2 =
      (3*a*b+2) + B*(3*b*c+3*a*d+3*B*c*d) := by ring
  rw [expand] at fine'
  have coarse : B ∣ 3*a*b+2 :=
    (Nat.dvd_add_iff_left (dvd_mul_right B _)).mpr ((dvd_mul_left B 10).trans fine')
  have ht : B*t = 3*a*b+2 := Nat.mul_div_cancel' coarse
  have hsum : 10 ∣ t+3*b*c+3*a*d+3*B*c*d := by
    apply Nat.dvd_of_mul_dvd_mul_left hB
    convert fine' using 1
    · ring
    · rw [← ht]; ring
  obtain ⟨w, hw⟩ := h10
  let i := a/10
  let j := b/10
  have hai : a = 10*i+7 := by dsimp [i]; omega
  have hbj : b = 10*j+8 := by dsimp [j]; omega
  have split : t+3*b*c+3*a*d+3*B*c*d =
      t+4*c+d+10*(3*j*c+2*c+3*i*d+2*d+3*w*c*d) := by rw [hai,hbj,hw]; ring
  rw [split] at hsum
  change d = 9*(t+4*c)%10
  omega

private theorem word_test (s : List ℕ) (small : ∀ x ∈ s, x<10)
    (eqn : 3*high s*low s+2=2*10^(2*s.length))
    (k : ℕ) (hk : k ≤ s.length) :
    checkEnd (10^k) (digitsAt s s.reverse k) = true := by
  have a := ends s small k hk
  have b := ends s.reverse (fun z h => small z (List.mem_reverse.mp h)) k (by simpa using hk)
  simp only [List.reverse_reverse,List.length_reverse] at b
  apply decide_eq_true
  apply prefix_tests (10^k) (10^(s.length-k)) (high s) (low s) _ _ _ _ (by positivity) _
    a.2.1 a.2.2 b.2.1 b.2.2 a.1 b.1
  rw [←pow_add,Nat.add_sub_of_le hk,← pow_mul, Nat.mul_comm s.length 2]
  exact eqn

private theorem extend_word (s : List ℕ) (k : ℕ) (hk : k < s.length) :
    digitsAt s s.reverse (k+1) = appendDigits (digitsAt s s.reverse k) (10^k)
      (s[k]) (s.reverse[k]'(by simpa using hk)) := by
  obtain ⟨ax,bx⟩ := prefix_extend s k hk
  obtain ⟨ay,by'⟩ := prefix_extend s.reverse k (by simpa using hk)
  simp only [digitsAt,appendDigits,high,low,ax,bx,ay,by']

theorem seed_suffixes {n h} (hc : Deep.Pure n h) :
    h.revX % 10 = 7 ∧ h.revY % 10 = 8 := by
  induction hc with
  | start => decide
  | @extend k h a b hp _ ih =>
    have m0 : 10^(6*(k+3))%10 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_pow_self 10 (by omega))
    simpa only [Deep.block, Nat.add_mod, Nat.mul_mod _ (10^(6*(k+3))),
      m0, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod] using ih

/-- Every solution's next digits survive the complete-prefix expansion. -/
theorem solution_search {s : List ℕ} {r j t : ℕ}
    (small : ∀ d∈s,d<10) (eqn : 3*high s*low s+2=2*10^(2*s.length))
    (pj : 0<j) (fitsLength : j+t ≤ s.length)
    (h7 : (digitsAt s s.reverse j).revX%10=7)
    (h8 : (digitsAt s s.reverse j).revY%10=8)
    (defect : ¬IsPurePair (digitsAt s s.reverse (6*r+6))) :
    search (10^(6*r)*100000) t (10^j) (digitsAt s s.reverse j)=true := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    let e := digitsAt s s.reverse j
    let f := digitsAt s s.reverse (j+1)
    have hj : j < s.length := by omega
    have hj' : j < s.reverse.length := by simpa using hj
    let i := s[j]
    let d := s.reverse[j]
    have hi : i<10 := small i (List.getElem_mem ..)
    have hd : d<10 := small d (List.mem_reverse.mp (List.getElem_mem ..))
    have ext : f=appendDigits e (10^j) i d := extend_word s j hj
    have b10 : 10 ∣ 10^j := dvd_pow_self _ pj.ne'
    have h10 := Nat.mod_eq_zero_of_dvd b10
    have test := word_test s small eqn (j+1) (by omega)
    have check : 3*f.x*f.y < 2*(10*10^j)^2 ∧ 2*(10*10^j)^2 ≤ 3*(f.x+1)*(f.y+1) ∧
       (3*f.revX*f.revY+2)%(10*10^j) = 0 := by
      simpa only [checkEnd,decide_eq_true_eq,pow_succ' 10 j] using test
    have hv : d=(9*((3*e.revX*e.revY+2)/(10^j)+4*i))%10 := by
      apply forced_digit (by positivity) b10 h7 h8 hd
      simpa only [ext,appendDigits] using check.2.2
    have hbad : (10^j != 10^(6*r)*100000 || isExceptional f) = true := by
      by_cases scale : 10^j = 10^(6*r)*100000
      · have same : j=6*r+5 := by
          apply Nat.pow_right_injective (by decide : 1 < 10)
          change 10^j = 10^(6*r+5); rw [pow_add]; exact scale
        have ff : f=digitsAt s s.reverse (6*r+6) := by dsimp [f]; rw [same]
        have neg : ¬IsPurePair f := ff ▸ defect
        unfold IsPurePair at neg
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,not_or] at neg
        simp [scale,isExceptional]
        omega
      · simp [scale]
    rw [search]
    apply List.any_eq_true.mpr
    refine ⟨f, ?_, ?_⟩
    · apply List.mem_filterMap.mpr
      refine ⟨i,List.mem_range.mpr hi,?_⟩
      change (if decide (_ < _) && decide (_ ≤ _) && _ then some _ else none) = some f
      rw [←hv,←ext]
      simp [check.1,check.2.1,hbad]
    · rw [←pow_succ']
      apply ih (by omega) (by omega)
      · change f.revX%10=7
        rw [ext]
        change (e.revX+10^j*i)%10=7
        simpa [Nat.add_mod,Nat.mul_mod,h10] using h7
      · change f.revY%10=8
        rw [ext]
        change (e.revY+10^j*d)%10=8
        simpa [Nat.add_mod,Nat.mul_mod,h10] using h8

end ReversalSixes.SmallCuts

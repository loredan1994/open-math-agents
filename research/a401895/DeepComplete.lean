import TilingFilter

namespace ReversalSixes.Deep

/-- One paired prefix of pure six-digit blocks. Positions are indexed from the
    first printed digit. `a` and `b` store the binary occupancy flags. -/
structure Head where
  a : ℕ
  b : ℕ
  x : ℕ
  y : ℕ
  revX : ℕ
  revY : ℕ
  deriving Repr, DecidableEq

def startHead : Head := ⟨1,7,777000000000000000,858000858000858000,777,858000858000858⟩

def block (h : Head) (j : ℕ) (a b : ℕ) : Head :=
  ⟨h.a+a*2^j, h.b+b*2^j,10^6*h.x+777000*a,10^6*h.y+858000*b,
   h.revX+777*a*10^(6*j),h.revY+858*b*10^(6*j)⟩

def prevCount (h : Head) (j : ℕ) : ℕ :=
  ((List.range j).filter (fun i => h.a.testBit i && h.b.testBit (j-i))).length

def ways (h : Head) (j : ℕ) : List Head :=
  match prevCount h j with
  | 0 => [block h j 0 1,block h j 1 0]
  | 1 => [block h j 0 0]
  | _ => []

def heads : ℕ → List Head
  | 0 => [startHead]
  | k+1 => (heads k).flatMap fun h => ways h (k+3)

/-- A head satisfying the necessary convolution law at every pure block. -/
inductive Pure : ℕ → Head → Prop
 | start : Pure 0 startHead
 | extend {k h a b} : Pure k h → prevCount h (k+3)+a+b=1 →
    Pure (k+1) (block h (k+3) a b)

theorem pure_mem {k h} (hp : Pure k h) : h ∈ heads k := by
  induction hp with
  | start => simp [heads]
  | @extend k h a b _ he ih =>
    apply List.mem_flatMap.mpr
    refine ⟨_,ih,?_⟩
    rcases (show prevCount h (k+3) = 0 ∨ prevCount h (k+3) = 1 by omega) with hh | hh
    · rcases (show (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [ways,hh]
    · obtain ⟨rfl,rfl⟩ : a=0 ∧ b=0 := by omega
      simp [ways,hh]

abbrev D : ℕ := 10^174

def passes (h : Head) (m : ℕ) (e : Ends) : Bool := decide (
    3*(h.y*e.x+h.x*e.y) ≤ 2*m*D ∧
    2*m*D ≤ 3*((h.y+1)*(e.x+1)+(h.x+1)*(e.y+1))+5*m ∧
    (2+3*(h.revY*e.revX+h.revX*e.revY)) % m = 0)

def exceptional (e : Ends) : Bool := decide ((e.x,e.y) ≠ (0,858000) ∧ (e.x,e.y) ≠ (777000,0))

def nextDigit (h : Head) (m : ℕ) (e : Ends) (i : ℕ) : ℕ :=
  (10-(((2+3*(h.revY*e.revX+h.revX*e.revY))/m +4*i)%10))%10

private theorem forced {h : Head} {m i j : ℕ} {e : Ends} (hm : 0 < m)
    (hx : h.revX%10=7) (hy : h.revY%10=8) (hj : j< 10)
    (fine : passes h (10*m) (appendDigits e m i j)=true) : j=nextDigit h m e i := by
  obtain ⟨_,_,hd⟩ := of_decide_eq_true fine
  let w := 2+3*(h.revY*e.revX+h.revX*e.revY)
  have ext : 10*m ∣ w+m*(3*h.revY*i+3*h.revX*j) := by
    convert (Nat.dvd_of_mod_eq_zero hd) using 1 <;> dsimp [appendDigits,w] <;> ring
  have coarse : m ∣ w := (Nat.dvd_add_iff_left (dvd_mul_right m _)).mpr ((dvd_mul_left m 10).trans ext)
  have hw : m*(w/m)=w := Nat.mul_div_cancel' coarse
  have ten : 10 ∣ w/m + 3*h.revY*i + 3*h.revX*j := by
    apply Nat.dvd_of_mul_dvd_mul_left hm
    rw [Nat.mul_comm m 10]
    convert ext using 1
    rw [Nat.mul_add,Nat.mul_add,hw]; ring
  have ax : h.revX = 10*(h.revX/10)+7 := by omega
  have ay : h.revY = 10*(h.revY/10)+8 := by omega
  have expan : 3*h.revY*i+3*h.revX*j = 4*i+j+10*((3*(h.revY/10)+2)*i+(3*(h.revX/10)+2)*j) := by
    linear_combination 3*i*ay + 3*j*ax
  rw [Nat.add_assoc,expan,←Nat.add_assoc] at ten
  have mod10 := Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_iff_left (dvd_mul_right 10 _)).mpr ten)
  change j=(10-((w/m+4*i)%10))%10
  omega

def choices (h : Head) (m : ℕ) (e : Ends) : List Ends :=
  ((List.range 10).map (fun i => appendDigits e m i (nextDigit h m e i))).filter
    (fun f => passes h (10*m) f && (m != 100000 || exceptional f))

/-- Empty search states can be discarded immediately, at any remaining depth. -/
def survives (h : Head) : ℕ → ℕ → Ends → Bool
 | 0, _, _ => true
 | k+1,m,e => (choices h m e).any (survives h k (10*m))

inductive Trace (h : Head) : ℕ → ℕ → Ends → Prop
  | done {m e} : Trace h 0 m e
  | extend {k m e i j} : i< 10 → j< 10 →
      passes h (10*m) (appendDigits e m i j) = true →
      (m=100000 → exceptional (appendDigits e m i j) = true) →
      Trace h k (10*m) (appendDigits e m i j) → Trace h (k+1) m e

theorem trace_survives {h k m e} (hx : h.revX%10=7) (hy : h.revY%10=8)
    (hm : 0 < m) (hp : Trace h k m e) : survives h k m e = true := by
  induction hp with
  | done => rfl
  | @extend k m e i j hi hj ht hbad _ ih =>
    apply List.any_eq_true.mpr
    refine ⟨_,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,List.mem_range.mpr hi,?_⟩,?_⟩,ih (by positivity)⟩
    · rw [←forced hm hx hy hj ht]
    · simp only [ht,Bool.true_and,Bool.or_eq_true,bne_iff_ne]
      by_cases b : m = 100000
      · exact Or.inr (hbad b)
      · exact Or.inl b

end ReversalSixes.Deep

namespace ReversalSixes.Deep

theorem trace_take {h k m e} (p : Trace h k m e) (i : ℕ) (le : i ≤ k) : Trace h i m e := by
  induction p generalizing i with
  | done =>
    have hi : i=0 := by omega
    subst i
    exact .done
  | extend hi hj hp hx _ ih =>
    cases i with
    | zero => exact .done
    | succ i => exact .extend hi hj hp hx (ih i (by omega))

def advance (h : Head) : ℕ → ℕ → List Ends → List Ends
  | 0,_,es => es
  | k+1,m,es => advance h k (10*m) (es.flatMap (choices h m))

theorem advance_add (h : Head) (a b m : ℕ) (es : List Ends) :
    advance h (a+b) m es = advance h b (10^a*m) (advance h a m es) := by
  induction a generalizing m es with
  | zero => simp [advance]
  | succ a ih => simp only [Nat.succ_add, advance, ih, pow_succ]; rw [Nat.mul_assoc]

theorem advance_nonempty {h k m e} (hx : h.revX%10=7) (hy : h.revY%10=8) (hm : 0 < m)
    (p : Trace h k m e) (es : List Ends) (he : e∈es) : advance h k m es ≠ [] := by
  induction p generalizing es with
  | done => simpa [advance] using List.ne_nil_of_mem he
  | @extend k m e i j hi hj ht hbad _ ih =>
    apply ih (by positivity) _ (List.mem_flatMap.mpr ⟨e,he,?_⟩)
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,List.mem_range.mpr hi,?_⟩,?_⟩
    · rw [←forced hm hx hy hj ht]
    · simp only [ht,Bool.true_and,Bool.or_eq_true,bne_iff_ne]
      exact or_iff_not_imp_left.mpr fun eq => hbad (by simpa using eq)

end ReversalSixes.Deep

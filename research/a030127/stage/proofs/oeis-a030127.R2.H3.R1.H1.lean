import OMAReductions.R_oeis_a030127_R2_H3_R1

import Mathlib

/- Paul D. Hanna posed the conjecture. Robertboy18 contributed the catalogue formulation. The geometric first block appears in Hernandez Juan, A Note on Somos Sequences, section 2.1, and ordinarybob developed the two denominator tests. -/


/-! First numerator parity for Paul D. Hanna's Somos conjecture, with the
catalogue recurrence formalized by Robertboy18. -/
namespace HannaSomos.Parity

private theorem icc_one (n : ℕ) : (∑ _j ∈ Finset.Icc 1 n, (1 : ZMod 2)) = n := by
  simp [Nat.card_Icc]

/-- A block of even width has exactly one zero in the first two blocks. -/
theorem even_prefix {n : ℕ} (hn : 8 ≤ n) (even : Even (n/2)) (s : ℕ → ZMod 2)
    (init : ∀ i < n, s i = 1)
    (rec : ∀ m, n ≤ m → m < 2*n →
       s m = ∑ j ∈ Finset.Icc 1 (n/2), s (m-j)*s (m-n+j)) :
    ∀ i < 2*n, s i = if i=n then 0 else 1 := by
  have hn0 : ((n/2 : ℕ) : ZMod 2)=0 := by
    obtain ⟨v,hv⟩ := even
    rw [hv,Nat.cast_add,←two_mul]
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro ub
    by_cases lt : i<n
    · rw [if_neg (by omega),init i lt]
    rw [rec i (by omega) ub]
    by_cases eq : i=n
    · subst i
      rw [if_pos rfl,←hn0,←icc_one]
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨jl,ju⟩ := Finset.mem_Icc.mp hj
      rw [init _ (by omega),init _ (by omega),one_mul]
    rw [if_neg eq]
    let k := if i-n ≤ n/2 then i-n else 2*n-i
    have km : k ∈ Finset.Icc 1 (n/2) := by
      apply Finset.mem_Icc.mpr
      dsimp [k]
      split <;> constructor <;> omega
    have prod (j : ℕ) (hj : j ∈ Finset.Icc 1 (n/2)) :
        s (i-j)*s (i-n+j) = 1 - (if j=k then (1 : ZMod 2) else 0) := by
      obtain ⟨jl,ju⟩ := Finset.mem_Icc.mp hj
      rw [ih _ (by omega) (by omega),ih _ (by omega) (by omega)]
      dsimp [k]
      split_ifs <;> first | omega | decide
    rw [Finset.sum_congr rfl prod,Finset.sum_sub_distrib,icc_one,hn0]
    simp [km]

theorem first_num_even {n : ℕ} (hn : 8 ≤ n) (even : Even (n/2)) (s : ℕ → ZMod 2)
    (init : ∀ i < n, s i = 1)
    (rec : ∀ m, n ≤ m → m < 2*n →
       s m = ∑ j ∈ Finset.Icc 1 (n/2), s (m-j)*s (m-n+j)) :
    (∑ j ∈ Finset.Icc 1 (n/2), s (2*n-j)*s (n+j)) = 0 := by
  have block := even_prefix hn even s init rec
  have eq := Finset.sum_congr (s₁:=Finset.Icc 1 (n/2)) rfl (g:=fun _ => (1 : ZMod 2))
    (f:=fun j => s (2*n-j)*s (n+j)) (by
      intro j hj
      obtain ⟨jl,ju⟩ := Finset.mem_Icc.mp hj
      rw [block _ (by omega),block _ (by omega),if_neg (by omega),if_neg (by omega),one_mul])
  obtain ⟨v,hv⟩ := even
  rw [eq,icc_one,hv,Nat.cast_add,←two_mul]
  rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]

/-- The catalogue rational first numerator is an even integer whenever its
first possible denominator is even. -/
theorem even_rational_numerator {n : ℕ} {S : ℕ → ℚ} (hn : 8 ≤ n)
    (even : Even (n/2)) (init : ∀ i, i < n → S i=1)
    (rec : ∀ m, n ≤ m → S m=(∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j))/S (m-n)) :
    ∃ z : ℤ, (∑ j ∈ Finset.Icc 1 (n/2), S (2*n-j)*S (n+j)) = 2*(z : ℚ) := by
  have all (m : ℕ) : ∃ z : ℤ, m < 2*n → S m = z := by
    by_cases ht : m<2*n
    · obtain ⟨z,hz⟩ := HannaSomos.Common.integral_before hn init rec m ht
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun h => (ht h).elim⟩
  choose u hu using all
  let s : ℕ → ZMod 2 := fun i => (u i : ZMod 2)
  have seeded (i : ℕ) (hi : i<n) : s i=1 := by
    have eq : u i=1 := by
      exact_mod_cast (show (u i : ℚ)=1 from (hu i (by omega)).symm.trans (init i hi))
    simp [s,eq]
  have block (m : ℕ) (lo : n ≤ m) (hi : m<2*n) :
      s m = ∑ j ∈ Finset.Icc 1 (n/2), s (m-j)*s (m-n+j) := by
    have zeq : u m = ∑ j ∈ Finset.Icc 1 (n/2), u (m-j)*u (m-n+j) := by
      have qeq : (u m : ℚ) = ∑ j ∈ Finset.Icc 1 (n/2), (u (m-j) : ℚ)*(u (m-n+j) : ℚ) := by
        rw [←hu m hi, rec m lo,init (m-n) (by omega),div_one]
        apply Finset.sum_congr rfl
        intro j hj
        obtain ⟨jl,ju⟩ := Finset.mem_Icc.mp hj
        rw [hu _ (by omega), hu _ (by omega)]
      exact_mod_cast qeq
    simpa [s] using congrArg (Int.castRingHom (ZMod 2)) zeq
  let v := ∑ j ∈ Finset.Icc 1 (n/2), u (2*n-j)*u (n+j)
  have modtwo : (v : ZMod 2)=0 := by
    simpa [v,s] using first_num_even hn even s seeded block
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd v 2).mp modtwo
  refine ⟨k, ?_⟩
  have body : (∑ j ∈ Finset.Icc 1 (n/2), S (2*n-j)*S (n+j)) = (v : ℚ) := by
    dsimp [v]
    push_cast
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨jl,ju⟩ := Finset.mem_Icc.mp hj
    rw [hu _ (by omega), hu _ (by omega)]
  rw [body,hk]
  push_cast
  rfl

end HannaSomos.Parity


/-! Expansion of the Somos first block for even order, in any commutative ring.
The initial geometric block and its expansion are used by Hernandez Juan (2026).
-/
namespace HannaSomos.ParityBlock
variable {R : Type*} [CommRing R]

private theorem sum_cut {f : ℕ → R} {h s : ℕ} (hs : s<h) :
    (∑ i ∈ Finset.range h, if i ≤ s then f i else 0) = ∑ i ∈ Finset.range (s+1), f i := by
  have eq : h=(s+1)+(h-(s+1)) := by omega
  conv_lhs => rw [eq,Finset.sum_range_add]
  have lhs : (∑ i ∈ Finset.range (s+1), if i ≤ s then f i else 0)=∑ i ∈ Finset.range (s+1), f i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_pos (by have := Finset.mem_range.mp hi; omega)]
  rw [lhs]
  simp [show ∀ x : ℕ, ¬ s+1+x ≤ s by intro; omega]

theorem lower_geometric {h : ℕ} (b c : ℕ → R)
    (init : ∀ i<2*h, b i=1) (shift : ∀ i, b (2*h+i)=1+c i)
    (rec : ∀ t<2*h, b (2*h+t) = ∑ j ∈ Finset.range h, b (2*h+t-(j+1))*b (t+(j+1))) :
    ∀ t<h, c t = ((h : R)-1)*2^t := by
  have ex (t : ℕ) (ht : t<h) : c t = (h : R)-1 + ∑ i ∈ Finset.range t, c i := by
    have eq := rec t (by omega)
    rw [shift] at eq
    have terms (j : ℕ) (hj : j ∈ Finset.range h) :
        b (2*h+t-(j+1))*b (t+(j+1))=1+(if j<t then c (t-1-j) else 0) := by
      have ub := Finset.mem_range.mp hj
      rw [init (t+(j+1)) (by omega),mul_one]
      split_ifs with lt
      · rw [show 2*h+t-(j+1)=2*h+(t-1-j) by omega,shift]
      · rw [init _ (by omega),add_zero]
    have cutoff : (∑ j ∈ Finset.range h, if j<t then c (t-1-j) else 0) = ∑ j ∈ Finset.range t, c j := by
      cases t with
      | zero => simp
      | succ u =>
        simp only [Nat.lt_succ_iff]
        rw [sum_cut (f:=fun j => c (u+1-1-j)) (by omega : u<h)]
        exact Finset.sum_range_reflect c (u+1)
    rw [Finset.sum_congr rfl terms,Finset.sum_add_distrib,cutoff] at eq
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at eq
    linear_combination eq
  intro t
  induction t with
  | zero => intro ht; simp [ex 0 ht]
  | succ t ih =>
    intro ht
    have curr := ex t (by omega)
    have prev := ih (by omega)
    rw [ex _ ht,Finset.sum_range_succ,pow_succ]; linear_combination -curr+2*prev


theorem upper_expansion {h : ℕ} (b c : ℕ → R)
    (init : ∀ i<2*h, b i=1) (shift : ∀ i, b (2*h+i)=1+c i)
    (rec : ∀ t<2*h, b (2*h+t) = ∑ j ∈ Finset.range h, b (2*h+t-(j+1))*b (t+(j+1)))
    (s : ℕ) (hs : s<h) :
    c (h+s) = ((h : R)-1) + (∑ i ∈ Finset.range (h+s), c i) + c s
      + ∑ i ∈ Finset.range (s+1), c i * c (2*s-i) := by
  have eq := rec (h+s) (by omega)
  rw [shift,←Finset.sum_range_reflect] at eq
  have terms (i : ℕ) (hi : i∈Finset.range h) :
      b (2*h+(h+s)-(h-1-i+1))*b (h+s+(h-1-i+1)) =
      1 + c (s+i) + (if i ≤ s then c (s-i) else 0) +
        (if i ≤ s then c (s-i)*c (s+i) else 0) := by
    have bound := Finset.mem_range.mp hi
    rw [show 2*h+(h+s)-(h-1-i+1)=2*h+(s+i) by omega,shift]
    by_cases small : i ≤ s
    · rw [show h+s+(h-1-i+1)=2*h+(s-i) by omega,shift,if_pos small,if_pos small]
      ring
    · rw [init _ (by omega),if_neg small,if_neg small]; ring
  rw [Finset.sum_congr rfl terms,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib,sum_cut (f:=fun i => c (s-i)) hs,
    sum_cut (f:=fun i => c (s-i)*c (s+i)) hs] at eq
  have single : (∑ i ∈ Finset.range (s+1), c (s-i))=∑ i ∈ Finset.range (s+1), c i := by
    simpa using Finset.sum_range_reflect c (s+1)
  have cross : (∑ i ∈ Finset.range (s+1), c (s-i)*c (s+i)) =
      ∑ i ∈ Finset.range (s+1), c i * c (2*s-i) := by
    rw [←Finset.sum_range_reflect (fun i => c (s-i)*c (s+i))]
    apply Finset.sum_congr rfl
    intro i hi
    have lim := Finset.mem_range.mp hi
    congr 2 <;> omega
  rw [single,cross,Finset.sum_range_succ] at eq
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at eq
  rw [Nat.add_comm h s,Finset.sum_range_add]
  rw [Nat.add_comm h s] at eq
  linear_combination eq

end HannaSomos.ParityBlock


/-! Finite sums in the first numerator after division of block differences by 2.
This is the modulo-four step in the modulo-eight computation. -/
namespace HannaSomos.ParityNumerator

private theorem four : (4 : ZMod 4)=0 := by decide

private theorem sum_impulse (G : ℕ → ZMod 4) (G0 : G 0=0) (k : ℕ) :
    (∑ i ∈ Finset.range (k+2), (G i + G (i-1) + 2*G (i-2))) =
        G (k+1) + 2*G k := by
  induction k with
  | zero => simp [Finset.sum_range_succ,G0]
  | succ k ih =>
    rw [show k+1+2=(k+2)+1 by omega, Finset.sum_range_succ, ih]
    simp only [show k+2-1=k+1 by omega,show k+2-2=k by omega]
    linear_combination G k * four

theorem front_sum (u : ℕ → ZMod 4) {h : ℕ} (large : 4≤h)
    (u0 : u 0=0) (u1 : u 1 = -1) (u2 : u 2= -2)
    (low : ∀ t, 3≤t → t<h → u t=0) : ∑ i ∈ Finset.range h, u i=1 := by
  have hh : h=3+(h-3) := by omega
  conv_lhs => rw [hh,Finset.sum_range_add]
  have z : (∑ i ∈ Finset.range (h-3), u (3+i))=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have := Finset.mem_range.mp hi
    exact low _ (by omega) (by omega)
  rw [z]
  simp [Finset.sum_range_succ,u0,u1,u2]
  decide

/-- The halved upper-block impulse sum collapses to its last two inputs. -/
theorem total_block {h : ℕ} (large : 8≤h) (u G : ℕ → ZMod 4)
    (u0 : u 0=0) (u1 : u 1 = -1) (u2 : u 2= -2)
    (low : ∀ t, 3≤t → t≤h → u t=0) (G0 : G 0=0)
    (upper : ∀ s<h, u (h+s)=G s + G (s-1) + 2*G (s-2)) :
    ∑ i ∈ Finset.range (2*h), u i = 1 + G (h-1) + 2*G (h-2) := by
  rw [two_mul,Finset.sum_range_add,front_sum u (by omega) u0 u1 u2 (fun t l r => low t l r.le),
    Finset.sum_congr rfl (fun i hi => upper i (Finset.mem_range.mp hi))]
  have ih := sum_impulse G G0 (h-2)
  rw [show h-2+2=h by omega,show h-2+1=h-1 by omega] at ih
  rw [ih]; ring

/-- Abstract numerator formula in Z/4 after writing every odd positive-index
block entry as 1+2u. The two boundary inputs in G are evaluated directly. -/
theorem half_num {h : ℕ} (large : 8≤h) (u G : ℕ → ZMod 4)
    (u0 : u 0=0) (u1 : u 1 = -1) (u2 : u 2= -2)
    (low : ∀ t, 3≤t → t≤h → u t=0) (G0 : G 0=0)
    (upper : ∀ s<h, u (h+s)=G s + G (s-1) + 2*G (s-2))
    (correction : ∀ s, 0<s → s<h → G s=u s-u (2*s)-2*u (2*s-1)) :
    (∑ j ∈ Finset.range h, (u (j+1)+u (2*h-(j+1)) + 2*u (j+1)*u (2*h-(j+1)))) =
      1+u (2*h-2)-2*u (2*h-3) := by
  have linear : (∑ j ∈ Finset.range h, (u (j+1)+u (2*h-(j+1)))) =
      ∑ i ∈ Finset.range (2*h), u i := by
    rw [Finset.sum_add_distrib,two_mul,Finset.sum_range_add]
    have a := Finset.sum_range_succ' u h
    rw [Finset.sum_range_succ,u0,low h (by omega) le_rfl] at a
    simp only [add_zero] at a
    rw [←a,←Finset.sum_range_reflect (fun i => u (h+h-(i+1)))]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    congr 1
    omega
  have cross : (∑ j ∈ Finset.range h, 2*u (j+1)*u (2*h-(j+1))) = -2*u (2*h-1) := by
    rw [Finset.sum_eq_single 0]
    · simp [u1]
    · intro b hb b0
      have := Finset.mem_range.mp hb
      by_cases b1 : b=1
      · subst b
        rw [show 1+1=2 from rfl,u2]
        linear_combination -u (2*h-(1+1)) * four
      · rw [low (b+1) (by omega) (by omega)]; ring
    · simp [show 0<h by omega]
  rw [Finset.sum_add_distrib,linear,cross,total_block large u G u0 u1 u2 low G0 upper]
  have last := upper (h-1) (by omega)
  rw [show h+(h-1)=2*h-1 by omega,show h-1-1=h-2 by omega, show h-1-2=h-3 by omega] at last
  rw [last]
  have g1 := correction (h-1) (by omega) (by omega)
  rw [low (h-1) (by omega) (by omega), show 2*(h-1)=2*h-2 by omega,
    show 2*h-2-1=2*h-3 by omega] at g1
  rw [g1]
  linear_combination (-G (h-3)+u (2*h-3)) * four

end HannaSomos.ParityNumerator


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

end HannaSomos.ParityImpulse


/-! Passage from the integral Somos block to the modulo-four half-block. -/
namespace HannaSomos.ParityNormalize

theorem normalized {k : ℕ} (hk : 0<k) (b c v : ℕ → ℤ)
    (init : ∀ i<2*(8*k), b i=1) (shift : ∀ i, b (2*(8*k)+i)=1+c i)
    (rec : ∀ t<2*(8*k), b (2*(8*k)+t) =
      ∑ j ∈ Finset.range (8*k), b (2*(8*k)+t-(j+1))*b (t+(j+1)))
    (v0 : v 0=0) (half : ∀ i, 0 < i → i<2*(8*k) → c i=2*v i) :
    let h := 8*k
    let u := fun i => (v i : ZMod 4)
    let G := fun s => if s=0 then 0 else u s-u (2*s)-2*u (2*s-1)
    u 0=0 ∧ u 1= -1 ∧ u 2= -2 ∧ (∀ i, 3 ≤ i → i ≤ h → u i=0) ∧
      (∀ s<h, u (h+s)=G s+G (s-1)+2*G (s-2)) := by
  let h := 8*k
  let A : ℤ := (h:ℤ)-1
  let u := fun i => (v i : ZMod 4)
  let G := fun s => if s=0 then 0 else u s-u (2*s)-2*u (2*s-1)
  change u 0=0 ∧ u 1= -1 ∧ u 2= -2 ∧ (∀ i, 3 ≤ i → i ≤ h → u i=0) ∧ _
  have hh : 8≤h := by dsimp [h];omega
  have geo := HannaSomos.ParityBlock.lower_geometric (h:=h) b c init shift rec
  have c0 : c 0=A := by simpa [A] using geo 0 (by omega)
  have u0 : u 0=0 := by simp [u,v0]
  have A4 : (A:ZMod 4)= -1 := by
    simp [A,h,show (8 : ZMod 4)=0 by decide]
  have front (i : ℕ) (hi : i+1<h) : u (i+1) = -2^i := by
    have a := geo (i+1) hi
    rw [half (i+1) (by omega) (by omega),pow_succ] at a
    have he : v (i+1)=A*2^i := by dsimp [A];linarith
    change (v (i+1) : ZMod 4) = _
    rw [he]; push_cast;rw [A4];ring
  have u1 : u 1= -1 := by simpa using front 0 (by omega)
  have u2 : u 2= -2 := by simpa using front 1 (by omega)
  have small (i : ℕ) (lo : 3 ≤ i) (hi : i<h) : u i=0 := by
    obtain ⟨d,hd⟩ : ∃ d, i=(2+d)+1 := ⟨i-3,by omega⟩
    rw [hd,front _ (by omega),pow_add,show (2 : ZMod 4)^2=0 by decide,zero_mul,neg_zero]
  have split_prefix (m : ℕ) (pos : 0 < m) (lim : m≤2*h) :
      (∑ i ∈ Finset.range m,c i)=A+2*(∑ i ∈ Finset.range m,v i) := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
    rw [Finset.sum_range_succ',Finset.sum_range_succ' (f:=v),c0,v0,add_zero,Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun i hi => half (i+1) (by omega) (by have := Finset.mem_range.mp hi;omega))]
    ring
  have ex (s : ℕ) (hs : s<h) : u (h+s)=(-1)+(∑ i ∈ Finset.range (h+s),u i)+G s := by
    have upper := HannaSomos.ParityBlock.upper_expansion b c init shift rec s hs
    change c (h+s)=A+_+_+_ at upper
    rw [half _ (by omega) (by omega),split_prefix (h+s) (by omega) (by omega)] at upper
    by_cases sz : s=0
    · subst s
      simp only [Nat.add_zero,Nat.zero_add,Finset.sum_range_one,Nat.mul_zero,Nat.sub_self,c0] at upper
      have e : v h=A+(∑ i ∈ Finset.range h,v i)+4*(k:ℤ)*A := by
        have eqA : A+1=8*(k:ℤ) := by simp [A,h]
        nlinarith [congrArg (fun x : ℤ => A*x) eqA]
      simp only [Nat.add_zero]
      change (v h : ZMod 4)=_
      rw [e];push_cast;rw [A4]
      simp [G,u,show (4:ZMod 4)=0 by decide]
    · have summ : (∑ i ∈ Finset.range (s+1),c i*c (2*s-i)) =
          2*∑ i ∈ Finset.range (s+1), A*2^i*v (2*s-i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hb := Finset.mem_range.mp hi
        rw [geo i (by omega),half _ (by omega) (by omega)]
        dsimp [A];ring
      rw [summ,half s (by omega) (by omega)] at upper
      have e : v (h+s)=A+(∑ i ∈ Finset.range (h+s), v i)+v s+
          ∑ i ∈ Finset.range (s+1), A*2^i*v (2*s-i) := by linarith
      change (v (h+s) : ZMod 4)=_
      rw [e];push_cast;rw [A4]
      have corr := HannaSomos.ParityImpulse.geometric_correction u s (by omega)
      simp only [G,if_neg sz]; unfold u at corr ⊢;linear_combination corr
  have uh : u h=0 := by
    have eq := ex 0 (by omega)
    simp only [Nat.add_zero] at eq
    rw [HannaSomos.ParityNumerator.front_sum u (by omega) u0 u1 u2 small] at eq
    simpa [G] using eq
  refine ⟨u0,u1,u2,?_,HannaSomos.ParityImpulse.of_prefix u G (-1) (by simp [G]) uh ex⟩
  intro i lo hi
  rcases hi.eq_or_lt with eq|lt
  · simpa [eq] using uh
  · exact small i lo lt

end HannaSomos.ParityNormalize


/-! Weighted binary recurrence for the halved first-block differences. -/
namespace HannaSomos.ParityWeighted
private theorem four : (4 : ZMod 4)=0 := by decide

theorem weighted_branch {q : ℕ} (u G : ℕ → ZMod 4)
    (u0 : u 0=0) (u1 : u 1= -1) (u2 : u 2= -2)
    (low : ∀ t, 3≤t → t≤2*q+2 → u t=0)
    (G0 : G 0=0)
    (upper : ∀ s<2*q+2, u (2*q+2+s)=G s + G (s-1) + 2*G (s-2))
    (corr : ∀ s, 0<s → s<2*q+2 → G s=u s-u (2*s)-2*u (2*s-1))
    {d : ℕ} (lo : 0<d) (hi : d≤q) :
    let W := fun k => u (4*q+4-2*k)
    let V := fun k => u (4*q+4-2*k-1)
    W d + W (2*d) + W (2*d+1) =
       (if d=q then 1 else 0) + 2*(V (2*d)+V (2*d+1)+W (2*d+2)) := by
  dsimp only
  let s := 2*q+2-2*d
  have hs : s < 2*q+2 := by dsimp [s]; omega
  have hs2 : 2 ≤ s := by dsimp [s]; omega
  have full (k : ℕ) (ub : k<2*q+2) : G k=u k-u (2*k)-2*u (2*k-1) := by
    by_cases kz : k=0
    · subst k; simp [G0,u0]
    · exact corr k (by omega) ub
  have start := upper s hs
  rw [full s hs,full (s-1) (by omega),full (s-2) (by omega)] at start
  have src : u s+u (s-1)+2*u (s-2) = if d=q then 1 else 0 := by
    by_cases deq : d=q
    · have eq : s=2 := by dsimp [s];omega
      rw [if_pos deq,eq]; norm_num [u0,u1,u2]; decide
    rw [if_neg deq]
    have ge : 4 ≤ s := by dsimp [s];omega
    rw [low s (by omega) hs.le,low (s-1) (by omega) (by omega)]
    by_cases se : s=4
    · rw [se]; norm_num [u2]; decide
    · rw [low (s-2) (by omega) (by omega)]; ring
  rw [←src]
  have eqs :
      2*q+2+s=4*q+4-2*d ∧
      2*s=4*q+4-2*(2*d) ∧
      2*(s-1)=4*q+4-2*(2*d+1) ∧
      2*(s-2)=4*q+4-2*(2*d+2) := by
    dsimp [s]; omega
  obtain ⟨e0,e1,e2,e3⟩ := eqs
  rw [←e0,←e1,←e2,←e3,start]
  linear_combination -(u (2*(s-1)-1)+u (2*s-1)+u (2*(s-2)-1)+u (2*(s-2))) * four

theorem odd_branch {q : ℕ} (hq : 3 ≤ q) (u G : ℕ → ZMod 4)
    (u0 : u 0=0) (u1 : u 1= -1) (u2 : u 2= -2)
    (low : ∀ t, 3≤t → t≤2*q+2 → u t=0)
    (G0 : G 0=0)
    (upper : ∀ s<2*q+2, u (2*q+2+s)=G s + G (s-1) + 2*G (s-2))
    (corr : ∀ s, 0<s → s<2*q+2 → G s=u s-u (2*s)-2*u (2*s-1))
    {j : ℕ} (lo : 0<j) (hi : j≤2*q+1) :
    let W := fun k => u (4*q+4-2*k)
    let V := fun k => u (4*q+4-2*k-1)
    2*V j = 2*(W (2*j+1)+W (2*j+2)+(if j=q then 1 else 0)+(if j=2*q+1 then 1 else 0)) := by
  dsimp only
  have full (k : ℕ) (ub : k<2*q+2) : G k=u k-u (2*k)-2*u (2*k-1) := by
    by_cases kz : k=0
    · subst k; simp [G0,u0]
    · exact corr k (by omega) ub
  by_cases inTree : j≤q
  · let s := 2*q+1-2*j
    have hs : s<2*q+2 := by dsimp [s];omega
    have hpos : 0<s := by dsimp [s];omega
    have src : 2*(u s+u (s-1)) = 2*(if j=q then 1 else 0) := by
      by_cases jeq : j=q
      · have eq : s=1 := by dsimp [s];omega
        rw [if_pos jeq,eq]; norm_num [u0,u1]; decide
      rw [if_neg jeq]
      have ge : 3 ≤ s := by dsimp [s];omega
      rw [low s ge hs.le]
      by_cases se : s=3
      · rw [se];norm_num [u2];decide
      · rw [low (s-1) (by omega) (by omega)];ring
    have start := upper s hs
    rw [full s hs,full (s-1) (by omega)] at start
    rw [show 4*q+4-2*j-1=2*q+2+s by dsimp [s];omega,
      show 4*q+4-2*(2*j+1)=2*s by dsimp [s];omega,
      show 4*q+4-2*(2*j+2)=2*(s-1) by dsimp [s];omega,
      if_neg (by omega : j≠2*q+1),start]
    linear_combination src + (G (s-2)-u (2*s)-u (2*s-1)-u (2*(s-1))-u (2*(s-1)-1))*four
  · rw [show 4*q+4-2*(2*j+1)=0 by omega,show 4*q+4-2*(2*j+2)=0 by omega,u0,
      if_neg (by omega : j≠q)]
    by_cases jeq : j=2*q+1
    · rw [if_pos jeq,show 4*q+4-2*j-1=1 by omega,u1];decide
    · rw [if_neg jeq, low _ (by omega) (by omega)];ring

end HannaSomos.ParityWeighted


/-! Cancellation with alternating depth in the positive binary tree. -/
namespace HannaSomos.ParityAggregate

def weight (k : ℕ) : ZMod 4 := (-1)^k.log2

theorem weights (d : ℕ) (hd : 0<d) :
    weight (2*d) = -weight d ∧ weight (2*d+1) = -weight d := by
  have oddDepth : (2*d+1).log2=d.log2+1 := by
    rw [Nat.log2_def]
    split <;> first | omega | rw [show (2*d+1)/2=d by omega]
  simp [weight, Nat.log2_two_mul (by omega : d≠0),oddDepth,pow_succ]

private theorem pairs {R : Type*} [AddCommMonoid R] (f : ℕ → R) (k : ℕ) :
    ∑ j ∈ Finset.range (2*k), f j = ∑ j ∈ Finset.range k, (f (2*j) + f (2*j+1)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [show 2*(k+1) = 2*k+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]; ac_rfl

theorem signed_sum (W B : ℕ → ZMod 4) {M : ℕ} (hm : 0<M)
    (support : ∀ d, M≤d → W d=0)
    (rec : ∀ d, 0<d → W d+W (2*d)+W (2*d+1)=B d) :
    W 1 = ∑ j ∈ Finset.range (M-1), weight (j+1)*B (j+1) := by
  let A := fun i => weight i * W i
  have recA (d : ℕ) (pos : 0<d) :
      A d=A (2*d)+A (2*d+1)+weight d*B d := by
    obtain ⟨w0,w1⟩ := weights d pos
    dsimp [A]
    rw [w0,w1,←rec d pos]
    ring
  have eq (d : ℕ) : A d=A (2*d)+A (2*d+1)+
      (if d=0 then 0 else weight d*B d)-(if d=0 then A 1 else 0) := by
    by_cases ez : d=0
    · subst d;simp
    · simpa [ez] using recA d (by omega)
  have sums := Finset.sum_congr (s₁:=Finset.range M) rfl (fun d _ => eq d)
  have eqA : ∑ j ∈ Finset.range (2*M), A j = ∑ j ∈ Finset.range M,A j := by
    rw [two_mul,Finset.sum_range_add]
    simp [A,support]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←pairs,eqA] at sums
  simp [hm] at sums
  have e : A 1 = ∑ i ∈ Finset.range M, if i=0 then 0 else weight i*B i :=
    add_left_cancel ((eq_sub_iff_add_eq).mp sums)
  rw [show M=M-1+1 by omega,Finset.sum_range_succ'] at e
  simpa [A,weight,show Nat.log2 1 = 0 from rfl] using e

end HannaSomos.ParityAggregate

namespace HannaSomos.ParityTail

def tail (M : ℕ) (f : ℕ → ZMod 4) (a : ℕ) := ∑ i ∈ Finset.range M, f (a+i)
def bounded (M : ℕ) (f : ℕ → ZMod 4) := ∀ i, M ≤ i → f i=0

theorem add (M : ℕ) (f g : ℕ → ZMod 4) (a : ℕ) :
    tail M (fun i => f i+g i) a=tail M f a+tail M g a := by simp [tail,Finset.sum_add_distrib]
theorem smul (M : ℕ) (c : ZMod 4) (f : ℕ → ZMod 4) (a : ℕ) :
    tail M (fun i => c*f i) a=c*tail M f a := by simp [tail,Finset.mul_sum]
theorem congr {M a : ℕ} {f g : ℕ → ZMod 4} (eq : ∀ i, a ≤ i → f i=g i) :
    tail M f a=tail M g a := by
  apply Finset.sum_congr rfl; intro i _; apply eq;omega

theorem next {M : ℕ} (f : ℕ → ZMod 4) (sup : bounded M f) (a : ℕ) :
    tail M f a=f a+tail M f (a+1) := by
  have e := Finset.sum_range_succ' (fun i => f (a+i)) M
  rw [Finset.sum_range_succ, sup (a+M) (by omega),add_zero] at e
  unfold tail
  simp only [Nat.add_comm a 0,Nat.zero_add] at e
  rw [e]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _;congr 1;omega

private theorem pairs (f : ℕ → ZMod 4) (k : ℕ) :
    ∑ j ∈ Finset.range (2*k), f j = ∑ j ∈ Finset.range k, (f (2*j) + f (2*j+1)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [show 2*(k+1) = 2*k+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]; ac_rfl

theorem children {M : ℕ} (f : ℕ → ZMod 4) (sup : bounded M f) (a : ℕ) :
    tail M (fun i => f (2*i)+f (2*i+1)) a=tail M f (2*a) := by
  have cut : (∑ j ∈ Finset.range (2*M), f (2*a+j))=tail M f (2*a) := by
    rw [two_mul M,Finset.sum_range_add]
    have z (j : ℕ) : f (2*a+(M+j))=0 := sup _ (by omega)
    simp [tail,z]
  rw [←cut,pairs]
  unfold tail
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [show 2*(a+i)=2*a+2*i by omega,show 2*a+2*i+1=2*a+(2*i+1) by omega]

theorem delta {M q a : ℕ} (hqa : a ≤ q) (hqM : q < M) (v : ZMod 4) :
    tail M (fun i => if i=q then v else 0) a=v := by
  have key (i : ℕ) : (if a+i=q then v else 0) = (if i=q-a then v else 0) := by
    split_ifs <;> first | omega | rfl
  simp only [tail,key]
  simp [show q-a<M by omega]
end HannaSomos.ParityTail

namespace HannaSomos.ParityDigits
open HannaSomos.ParityTail

def ones (n : ℕ) : ℕ := if n<2 then 0 else ones (n/2)+n%2
termination_by n
decreasing_by omega

theorem ones_children (d : ℕ) (hd : 0<d) :
    ones (2*d)=ones d ∧ ones (2*d+1)=ones d+1 := by
  constructor
  · rw [ones,if_neg (by omega)]
    simp [show 2*d/2=d by omega,show 2*d%2=0 by omega]
  · rw [ones,if_neg (by omega)]
    simp [show (2*d+1)/2=d by omega,show (2*d+1)%2=1 by omega]

/-- A source at q contributes exactly once for each non-leading one in q. -/
theorem count {M q : ℕ} (hq : 1 ≤ q) (hm : q<M) (R : ℕ → ZMod 4)
    (sup : bounded M R)
    (rec : ∀ d, 0<d → R d=R (2*d)+R (2*d+1)+(if d=q then 2 else 0)) :
    tail M (fun d => R (2*d+1)) 1 = 2*(ones q : ZMod 4) := by
  let A := fun d => (ones d : ZMod 4)*R d
  have suppA : bounded M A := by intro i hi;simp [A,sup i hi]
  have point (d : ℕ) (hd : 1 ≤ d) : A d+R (2*d+1)=
      (A (2*d)+A (2*d+1))+(if d=q then 2*(ones q : ZMod 4) else 0) := by
    dsimp [A]
    rw [(ones_children d hd).1,(ones_children d hd).2,rec d hd,Nat.cast_add,Nat.cast_one]
    by_cases eq : d=q <;> simp [eq] <;> ring
  have eq := HannaSomos.ParityTail.congr (M:=M) point
  rw [add,add,children A suppA,delta hq hm,next A suppA 1] at eq
  have az : A 1=0 := by simp [A,show ones 1=0 by rw [ones, if_pos (by decide)]]
  rw [az,zero_add] at eq
  exact add_left_cancel eq

end HannaSomos.ParityDigits

namespace HannaSomos.ParityCorrection
open HannaSomos.ParityTail

private theorem shift (M : ℕ) (f : ℕ → ZMod 4) (a b : ℕ) :
    tail M (fun d => f (d+b)) a = tail M f (a+b) := by
  apply Finset.sum_congr rfl;intro i _; dsimp only;congr 1;omega

theorem total {M q : ℕ} (hq : 2 ≤ q) (hm : 2*q+1<M) (R T : ℕ → ZMod 4)
    (rSup : bounded M R) (tSup : bounded M T)
    (double : ∀ d, R d+R d=0)
    (rec : ∀ j, 0<j → T j=(R (2*j+1)+R (2*j+2))+
        (if j=q then 2 else 0)+(if j=2*q+1 then 2 else 0)) :
    tail M (fun d => (T (2*d)+T (2*d+1))+R (2*d+2)) 1+T 1 =
        tail M (fun d => R (2*d+1)) 1 := by
  let E := fun i => R (2*i)
  let O := fun i => R (2*i+1)
  have t2 := HannaSomos.ParityTail.congr (M:=M) (a:=2) (fun j hj => rec j (by omega))
  rw [add,add,delta hq (by omega),delta (by omega) hm] at t2
  have rSup' : bounded M (fun i => R (i+1)) := by intro i hi;apply rSup;omega
  have ch := children (fun i => R (i+1)) rSup' 2
  change tail M (fun d => R (2*d+1)+R (2*d+2)) 2 = _ at ch
  rw [shift] at ch
  rw [ch] at t2
  have t1 := rec 1 (by decide)
  simp only [show (1:ℕ)≠q by omega,show (1:ℕ)≠2*q+1 by omega,if_false,add_zero] at t1
  change T 1=R 3+R 4 at t1
  rw [add,children T tSup,t1,t2]
  have re : tail M (fun d => R (2*d+2)) 1=tail M E 2 := by
    change tail M (fun d => R (2*d+2)) 1 = tail M E (1+1)
    rw [←shift]
    apply HannaSomos.ParityTail.congr
    intro i hi;dsimp [E];congr 1
  rw [re]
  have r4 := next R rSup 4
  have cut := children R rSup 2
  change tail M (fun d => E d+O d) 2 = tail M R 4 at cut
  rw [add] at cut
  have oSup : bounded M O := by intro i hi;apply rSup;omega
  have o1 := next O oSup 1
  change tail M O 1 = R 3+tail M O 2 at o1
  change _=tail M O 1
  rw [o1]
  have ze : tail M E 2+tail M E 2=0 := by
    rw [←add]
    calc
      _ = tail M (fun _ => 0) 2 := HannaSomos.ParityTail.congr (fun i _ => double (2*i))
      _ = 0 := by simp [tail]
  have f : (4 : ZMod 4)=0 := by decide
  linear_combination -r4-cut+ze+f

end HannaSomos.ParityCorrection

namespace HannaSomos.ParityRootWeight
open HannaSomos.ParityTail HannaSomos.ParityAggregate

private theorem four : (4 : ZMod 4)=0 := by decide

theorem weight_twice (d : ℕ) : weight d * 2 = 2 := by
  unfold weight
  induction d.log2 with
  | zero => simp
  | succ i ih => rw [pow_succ];linear_combination -ih - four

theorem eval {M q : ℕ} (hq : 2 ≤ q) (hm : 2*q+1<M) (W C : ℕ → ZMod 4)
    (wSup : bounded M W) (cSup : bounded M C) (cTwo : ∀ i, C i+C i=0)
    (rec : ∀ d, 0<d → W d+W (2*d)+W (2*d+1)=
        (if d=q then 1 else 0)+(if d=2*q+1 then 2 else 0)+C d) :
    W 1=weight q+2+tail M C 1 := by
  let B := fun d => (if d=q then (1:ZMod 4) else 0)+(if d=2*q+1 then 2 else 0)+C d
  have sum := signed_sum W B (M:=M+1) (by omega) (fun d hi => wSup d (by omega)) rec
  simp only [Nat.add_one_sub_one] at sum
  have tailForm : W 1 = tail M (fun d => weight d*B d) 1 := by
    simpa [tail,Nat.add_comm 1] using sum
  have terms (i : ℕ) : weight i*B i=(if i=q then weight q else 0)+
      (if i=2*q+1 then 2 else 0)+C i := by
    have weightC : weight i*C i=C i := by
      have v := cTwo i
      unfold weight
      induction i.log2 with
      | zero => simp
      | succ d ih => rw [pow_succ];linear_combination -ih-v
    dsimp [B]
    rw [mul_add,mul_add,weightC]
    by_cases e1 : i=q <;> by_cases e2 : i=2*q+1 <;> simp [e1,e2,weight_twice,show 2*q+1≠q by omega]
  rw [tailForm,HannaSomos.ParityTail.congr (fun i _ => terms i),add,add,delta (by omega) (by omega),
    delta (by omega) hm]

end HannaSomos.ParityRootWeight

namespace HannaSomos.ParityCriterion
open HannaSomos.ParityTail HannaSomos.ParityAggregate HannaSomos.ParityDigits

private theorem four : (4 : ZMod 4)=0 := by decide
private theorem doubled (x : ZMod 4) : (2*x)+(2*x)=0 := by linear_combination x*four

theorem half_sum_q {q : ℕ} (hq : 3 ≤ q) (u G : ℕ → ZMod 4)
    (u0 : u 0=0) (u1 : u 1= -1) (u2 : u 2= -2)
    (low : ∀ t, 3≤t → t≤2*q+2 → u t=0)
    (G0 : G 0=0)
    (upper : ∀ s<2*q+2, u (2*q+2+s)=G s + G (s-1) + 2*G (s-2))
    (corr : ∀ s, 0<s → s<2*q+2 → G s=u s-u (2*s)-2*u (2*s-1)) :
    (∑ j ∈ Finset.range (2*q+2), (u (j+1)+u (4*q+4-(j+1))+
          2*u (j+1)*u (4*q+4-(j+1)))) = 1 + weight q + 2 + 2*(ones q : ZMod 4) := by
  let M := 4*q+6
  let W := fun d => u (4*q+4-2*d)
  let V := fun d => u (4*q+4-2*d-1)
  let R := fun d => 2*W d
  let T := fun d => 2*V d
  let C := fun d => (T (2*d)+T (2*d+1))+R (2*d+2)
  have wt (d : ℕ) (dlarge : q<d) : W d = if d=2*q+1 then 2 else 0 := by
    dsimp [W];split_ifs with edge
    · rw [show 4*q+4-2*d=2 by omega,u2];decide
    · by_cases far : 2*q+1<d
      · rw [show 4*q+4-2*d=0 by omega,u0]
      · exact low _ (by omega) (by omega)
  have vs (d : ℕ) (dlarge : 2*q+1<d) : V d=0 := by
    dsimp [V];rw [show 4*q+4-2*d-1=0 by omega,u0]
  have rfar (d : ℕ) (lim : q<d) : R d=0 := by
    dsimp [R]; rw [wt d lim];split_ifs <;> decide
  have Wsup : bounded M W := by
    intro d hd;dsimp [M] at hd;rw [wt d (by omega),if_neg (by omega)]
  have Rsup : bounded M R := by intro d hd;dsimp [M] at hd;exact rfar d (by omega)
  have Tsup : bounded M T := by intro d hd;dsimp [M] at hd;simp [T,vs d (by omega)]
  have Cfar (d : ℕ) (lim : q<d) : C d=0 := by
    simp [C,T,vs (2*d) (by omega),vs (2*d+1) (by omega),rfar (2*d+2) (by omega)]
  have Csup : bounded M C := by intro d hd;dsimp [M] at hd;exact Cfar d (by omega)
  have Ctwo (d : ℕ) : C d+C d=0 := by
    dsimp [C,R,T];linear_combination (V (2*d)+V (2*d+1)+W (2*d+2))*four
  have recW (d : ℕ) (hd : 0<d) : W d+W (2*d)+W (2*d+1)=
      (if d=q then 1 else 0)+(if d=2*q+1 then 2 else 0)+C d := by
    by_cases lim : d≤q
    · have e := HannaSomos.ParityWeighted.weighted_branch u G u0 u1 u2 low G0 upper corr hd lim
      change W d+W (2*d)+W (2*d+1)=(if d=q then 1 else 0)+2*(V (2*d)+V (2*d+1)+W (2*d+2)) at e
      rw [if_neg (by omega : d≠2*q+1),add_zero,e]
      dsimp [C,R,T];ring
    · rw [wt d (by omega),wt (2*d) (by omega),wt (2*d+1) (by omega),
        if_neg (by omega : 2*d≠2*q+1),if_neg (by omega : 2*d+1≠2*q+1),
        if_neg (by omega : d≠q),Cfar d (by omega)];ring
  have recR (d : ℕ) (hd : 0<d) : R d=R (2*d)+R (2*d+1)+(if d=q then 2 else 0) := by
    have e := recW d hd
    have ce := Ctwo d
    dsimp [R]
    split_ifs at e ⊢ <;> first | omega | linear_combination 2*e+ce-(W (2*d)+W (2*d+1))*four |
      linear_combination 2*e+ce+(1-W (2*d)-W (2*d+1))*four
  have recT (j : ℕ) (hj : 0<j) : T j=(R (2*j+1)+R (2*j+2))+
      (if j=q then 2 else 0)+(if j=2*q+1 then 2 else 0) := by
    by_cases lim : j≤2*q+1
    · have e := HannaSomos.ParityWeighted.odd_branch hq u G u0 u1 u2 low G0 upper corr hj lim
      change 2*V j=2*(W (2*j+1)+W (2*j+2)+(if j=q then 1 else 0)+(if j=2*q+1 then 1 else 0)) at e
      dsimp [T,R];rw [e];split_ifs <;> ring
    · rw [rfar _ (by omega),rfar _ (by omega),if_neg (by omega : j≠q),
        if_neg (by omega : j≠2*q+1)]
      simp [T,vs j (by omega)]
  have ev := HannaSomos.ParityRootWeight.eval (M:=M) (q:=q) (by omega) (by dsimp [M];omega)
    W C Wsup Csup Ctwo recW
  have co := HannaSomos.ParityCorrection.total (M:=M) (q:=q) (by omega) (by dsimp [M];omega)
    R T Rsup Tsup (fun d => doubled (W d)) recT
  have dig := HannaSomos.ParityDigits.count (M:=M) (q:=q) (by omega) (by dsimp [M];omega) R Rsup recR
  change tail M C 1+T 1=_ at co
  have num := HannaSomos.ParityNumerator.half_num (h:=2*q+2) (by omega) u G u0 u1 u2 low G0 upper corr
  rw [show 2*(2*q+2)=4*q+4 by omega] at num
  change _=1+W 1-T 1 at num
  linear_combination num+ev+co+dig-(V 1)*four

theorem half_sum {k : ℕ} (hk : 2 ≤ k) (u G : ℕ → ZMod 4)
    (u0 : u 0=0) (u1 : u 1= -1) (u2 : u 2= -2)
    (low : ∀ t, 3≤t → t≤8*k → u t=0)
    (G0 : G 0=0)
    (upper : ∀ s<8*k, u (8*k+s)=G s + G (s-1) + 2*G (s-2))
    (corr : ∀ s, 0<s → s<8*k → G s=u s-u (2*s)-2*u (2*s-1)) :
    (∑ j ∈ Finset.range (8*k), (u (j+1)+u (16*k-(j+1))+
          2*u (j+1)*u (16*k-(j+1)))) = 1 + weight (4*k-1) + 2 + 2*(ones (4*k-1) : ZMod 4) := by
  have order : 2*(4*k-1)+2=8*k := by omega
  have full : 4*(4*k-1)+4=16*k := by omega
  simpa only [order,full] using half_sum_q (q:=4*k-1) (by omega) u G u0 u1 u2
    (by rwa [order]) G0 (by rwa [order]) (by rwa [order])

private theorem family_value (r : ℕ) :
    let q := 4*(7*2^r)-1
    1 + weight q + 2 + 2*(ones q : ZMod 4)=2 := by
  dsimp only
  induction r with
  | zero =>
    change 1+weight 27+2+2*(ones 27 : ZMod 4)=2
    have eq : ones 27=3 := by
      rw [ones,ones,ones,ones,ones]
      decide
    rw [eq]
    decide
  | succ r ih =>
    let d := 4*(7*2^r)-1
    have hp : 0<2^r := Nat.two_pow_pos r
    have pos : 0<d := by dsimp [d];omega
    have e : 4*(7*2^(r+1))-1=2*d+1 := by dsimp [d];rw [pow_succ];omega
    rw [e, (weights d pos).2,(ones_children d pos).2, Nat.cast_add,Nat.cast_one]
    change 1+weight d+2+2*(ones d : ZMod 4)=2 at ih
    linear_combination ih - HannaSomos.ParityRootWeight.weight_twice d

theorem half_sum_family (r : ℕ) (u G : ℕ → ZMod 4)
    (u0 : u 0=0) (u1 : u 1= -1) (u2 : u 2= -2)
    (low : ∀ t, 3≤t → t≤8*(7*2^r) → u t=0)
    (G0 : G 0=0)
    (upper : ∀ s<8*(7*2^r), u (8*(7*2^r)+s)=G s + G (s-1) + 2*G (s-2))
    (corr : ∀ s, 0<s → s<8*(7*2^r) → G s=u s-u (2*s)-2*u (2*s-1)) :
    (∑ j ∈ Finset.range (8*(7*2^r)), (u (j+1)+u (16*(7*2^r)-(j+1))+
          2*u (j+1)*u (16*(7*2^r)-(j+1)))) = 2 := by
  exact (half_sum (k:=7*2^r) (by have := Nat.two_pow_pos r;omega)
    u G u0 u1 u2 low G0 upper corr).trans (family_value r)

end HannaSomos.ParityCriterion

namespace HannaSomos.ParityZeros
open HannaSomos.ParityAggregate HannaSomos.ParityDigits

/-- Number of zero digits in the ordinary unsigned binary representation
with no leading zeroes; zero is assigned zero for this counting convention. -/
def zeroDigits (n : ℕ) : ℕ := if n<2 then 0 else zeroDigits (n/2)+(1-n%2)
termination_by n
decreasing_by omega

theorem zero_children (d : ℕ) (hd : 0<d) :
    zeroDigits (2*d)=zeroDigits d+1 ∧ zeroDigits (2*d+1)=zeroDigits d := by
  constructor
  · rw [zeroDigits,if_neg (by omega)]
    simp [show 2*d/2=d by omega,show 2*d%2=0 by omega]
  · rw [zeroDigits,if_neg (by omega)]
    simp [show (2*d+1)/2=d by omega,show (2*d+1)%2=1 by omega]

theorem value (q : ℕ) (hq : 0<q) :
    1 + weight q + 2 + 2*(ones q : ZMod 4)=2*(zeroDigits q : ZMod 4) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases eq : q=1
    · subst q
      rw [ones,if_pos (by decide),zeroDigits,if_pos (by decide)];decide
    let p := q/2
    have hp : 0<p := by dsimp [p];omega
    have prev := ih p (by dsimp [p];omega) hp
    have ww := HannaSomos.ParityRootWeight.weight_twice p
    by_cases even : q%2=0
    · have e : q=2*p := by dsimp [p];omega
      rw [e,(weights p hp).1,(ones_children p hp).1,(zero_children p hp).1,Nat.cast_add,Nat.cast_one]
      have four : (4 : ZMod 4)=0 := by decide
      linear_combination prev-ww-four
    · have e : q=2*p+1 := by dsimp [p];omega
      rw [e,(weights p hp).2,(ones_children p hp).2,(zero_children p hp).2,Nat.cast_add,Nat.cast_one]
      linear_combination prev-ww

theorem coefficient (k : ℕ) (hk : 2 ≤ k) :
    1 + weight (4*k-1)+2+2*(ones (4*k-1) : ZMod 4)=2*(zeroDigits (k-1) : ZMod 4) := by
  rw [value _ (by omega),show 4*k-1=2*(2*(k-1)+1)+1 by omega,
    (zero_children _ (by omega)).2,(zero_children _ (by omega)).2]

theorem half_sum_odd {k : ℕ} (hk : 2 ≤ k) (odd : Odd (zeroDigits (k-1)))
    (u G : ℕ → ZMod 4) (u0 : u 0=0) (u1 : u 1= -1) (u2 : u 2= -2)
    (low : ∀ t, 3≤t → t≤8*k → u t=0)
    (G0 : G 0=0)
    (upper : ∀ s<8*k, u (8*k+s)=G s + G (s-1) + 2*G (s-2))
    (corr : ∀ s, 0<s → s<8*k → G s=u s-u (2*s)-2*u (2*s-1)) :
    (∑ j ∈ Finset.range (8*k), (u (j+1)+u (16*k-(j+1))+
          2*u (j+1)*u (16*k-(j+1)))) = 2 := by
  rw [HannaSomos.ParityCriterion.half_sum hk u G u0 u1 u2 low G0 upper corr,
    coefficient _ hk]
  obtain ⟨b, hb⟩ := odd
  rw [hb];push_cast
  have four : (4 : ZMod 4)=0 := by decide
  linear_combination (b : ZMod 4)*four

end HannaSomos.ParityZeros

namespace HannaSomos.ModEightRational

private theorem shift {R : Type*} [AddCommMonoid R] (h : ℕ) (f : ℕ → R) :
    ∑ j ∈ Finset.Icc 1 h, f j = ∑ i ∈ Finset.range h, f (i+1) := by
  have e : Finset.Icc 1 h = Finset.Ico 1 (h+1) := by ext; simp
  rw [e,Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

/-- Extract the normalized block, together with the exact rational identity
for its halved numerator, directly from the registered recurrence. -/
theorem rational_block {n k : ℕ} {S : ℕ → ℚ} (hk : 0 < k) (order : n=16*k)
    (init : ∀ i, i < n → S i=1)
    (rec : ∀ m, n ≤ m → S m=(∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j))/S (m-n)) :
    ∃ (u G : ℕ → ZMod 4) (T : ℤ),
      u 0=0 ∧ u 1= -1 ∧ u 2= -2 ∧ (∀ i, 3 ≤ i → i ≤ 8*k → u i=0) ∧ G 0=0 ∧
      (∀ s < 8*k, u (8*k+s)=G s+G (s-1)+2*G (s-2)) ∧
      (∀ s, 0 < s → s < 8*k → G s=u s-u (2*s)-2*u (2*s-1)) ∧
      S (2*n)*(8*(k:ℚ))=8*(k:ℚ)+2*(T:ℚ) ∧
      (T : ZMod 4)=∑ j ∈ Finset.range (8*k),
        (u (j+1)+u (16*k-(j+1))+2*u (j+1)*u (16*k-(j+1))) := by
  have hn : 8 ≤ n := by omega
  have hh : n/2=8*k := by omega
  have witness (i : ℕ) : ∃ z : ℤ, i < 2*n → S i=z := by
    by_cases hi : i < 2*n
    · obtain ⟨z,hz⟩ := Common.integral_before hn init rec i hi
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun a => (hi a).elim⟩
  choose b hb using witness
  have seeded (i : ℕ) (hi : i < n) : b i=1 := by
    exact_mod_cast ((hb i (by omega)).symm.trans (init i hi))
  have dyn (m : ℕ) (lo : n ≤ m) (hi : m < 2*n) :
      b m=∑ j ∈ Finset.Icc 1 (n/2),b (m-j)*b (m-n+j) := by
    have e := rec m lo
    rw [hb m hi,init _ (by omega : m-n < n),div_one] at e
    have f : (b m : ℚ)=∑ j ∈ Finset.Icc 1 (n/2),(b (m-j):ℚ)*(b (m-n+j):ℚ) := by
      rw [e]
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hj
      rw [hb _ (by omega : m-j < 2*n),hb _ (by omega : m-n+j < 2*n)]
    exact_mod_cast f
  let s := fun i => (b i : ZMod 2)
  have parity := Parity.even_prefix hn (show Even (n/2) from ⟨4*k,by omega⟩) s
    (fun i hi => by simp [s,seeded i hi]) (fun m lo hi => by
      simpa [s] using congrArg (Int.castRingHom (ZMod 2)) (dyn m lo hi))
  let c := fun i => b (n+i)-1
  let v := fun i => if i=0 then 0 else c i/2
  let u := fun i => (v i : ZMod 4)
  let G := fun s => if s=0 then 0 else u s-u (2*s)-2*u (2*s-1)
  have odd (i : ℕ) (lo : 0 < i) (hi : i < n) : c i=2*v i := by
    have p := parity (n+i) (by omega)
    rw [if_neg (by omega : n+i≠n)] at p
    have eq : ((c i:ℤ):ZMod 2)=0 := by simpa [c, s] using (sub_eq_zero.mpr p)
    have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd (c i) 2).mp eq
    simp only [v,if_neg (by omega : i≠0)]
    omega
  have nrep : 2*(8*k)=n := by omega
  have norm := ParityNormalize.normalized hk b c v
    (fun i hi => seeded i (by omega))
    (fun i => by simp [nrep,c])
    (fun t ht => by
      rw [nrep]
      have a := dyn (n+t) (by omega) (by omega)
      simpa only [shift,hh,Nat.add_sub_cancel_left] using a)
    (by simp [v]) (fun i lo hi => odd i lo (by omega))
  obtain ⟨u0,u1,u2,low,upper⟩ := norm
  let T := ∑ j ∈ Finset.range (8*k), (v (j+1)+v (n-(j+1))+2*v (j+1)*v (n-(j+1)))
  refine ⟨u,G,T,u0,u1,u2,low,by simp [G],upper,fun s lo _ => if_neg (by omega),?_,?_⟩
  · have first : S n=8*(k:ℚ) := by
      rw [rec n le_rfl,Nat.sub_self,init _ (by omega),div_one,shift]
      calc
        _ = ∑ _i ∈ Finset.range (n/2),(1:ℚ) := by
          apply Finset.sum_congr rfl
          intro i hi
          have := Finset.mem_range.mp hi
          rw [init _ (by omega : n-(i+1) < n),init _ (by omega : 0+(i+1) < n),one_mul]
        _ = _ := by simp [hh]
    have last := (eq_div_iff (ne_of_gt (Common.positive hn init rec (2*n-n)))).mp (rec (2*n) (by omega))
    rw [show 2*n-n=n by omega, first,shift,hh] at last
    rw [last]
    let V := fun i => (v i : ℚ)
    have val (i : ℕ) (lo : 0 < i) (hi : i < n) : S (n+i)=1+2*V i := by
      rw [hb _ (by omega)]
      have a := odd i lo hi
      dsimp [c] at a
      dsimp [V]
      exact_mod_cast (show b (n+i)=1+2*v i by omega)
    calc
      _ = ∑ j ∈ Finset.range (8*k),(1+2*(V (j+1)+V (n-(j+1))+2*V (j+1)*V (n-(j+1)))) := by
        apply Finset.sum_congr rfl
        intro j hj
        have := Finset.mem_range.mp hj
        rw [show 2*n-(j+1)=n+(n-(j+1)) by omega,val _ (by omega) (by omega),val _ (by omega) (by omega)]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum]
        simp [T,V]
  · simp [T,u,order]

/-- A residue of 2 for the halved numerator forces first failure at 2n. -/
theorem first_of_half_two {n k : ℕ} {S : ℕ → ℚ} (hk : 0 < k) (order : n=16*k)
    (init : ∀ i, i < n → S i=1)
    (rec : ∀ m, n ≤ m → S m=(∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j))/S (m-n))
    (crit : ∀ u G : ℕ → ZMod 4, u 0=0 → u 1= -1 → u 2= -2 →
      (∀ i, 3 ≤ i → i ≤ 8*k → u i=0) → G 0=0 →
      (∀ s < 8*k, u (8*k+s)=G s+G (s-1)+2*G (s-2)) →
      (∀ s, 0 < s → s < 8*k → G s=u s-u (2*s)-2*u (2*s-1)) →
      (∑ j ∈ Finset.range (8*k),(u (j+1)+u (16*k-(j+1))+2*u (j+1)*u (16*k-(j+1))))=2) :
    (¬ ∃ z : ℤ, S (2*n)=z) ∧ (∀ i, i < 2*n → ∃ z : ℤ, S i=z) := by
  obtain ⟨u,G,T,h0,h1,h2,low,z,up,cs,eq,v⟩ := rational_block hk order init rec
  rw [crit u G h0 h1 h2 low z up cs] at v
  refine ⟨?_,Common.integral_before (by omega) init rec⟩
  rintro ⟨a,ha⟩
  rw [ha] at eq
  have iEq : a*(8*(k:ℤ))=8*(k:ℤ)+2*T := by exact_mod_cast eq
  have Tval : T=4*((k:ℤ)*a-(k:ℤ)) := by linarith
  rw [Tval,Int.cast_mul,show ((4:ℤ):ZMod 4)=0 by decide,zero_mul] at v
  revert v
  decide

end HannaSomos.ModEightRational


/-! For these orders the halved numerator is two modulo four. Since the
half-order is a multiple of eight, cancellation cannot make the term integral. -/
namespace HannaSomos.EvenFamily

theorem first_at_twice {r n : ℕ} {S : ℕ → ℚ} (order : n=112*2^r)
    (init : ∀ i, i < n → S i=1)
    (rec : ∀ m, n ≤ m → S m=(∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j))/S (m-n)) :
    (¬ ∃ z : ℤ, S (2*n)=z) ∧ (∀ i, i < 2*n → ∃ z : ℤ, S i=z) := by
  apply ModEightRational.first_of_half_two (k:=7*2^r) (by positivity) (by rw [order];ring) init rec
  exact ParityCriterion.half_sum_family r

/-- For every k at least two the first denominator can be tested with the
binary expansion of 4k−1. Here ones counts its non-leading ones. -/
theorem first_of_binary_test {n k : ℕ} {S : ℕ → ℚ} (hk : 2 ≤ k) (order : n=16*k)
    (test : 1 + ParityAggregate.weight (4*k-1) + 2 +
      2*(ParityDigits.ones (4*k-1) : ZMod 4)=2)
    (init : ∀ i, i < n → S i=1)
    (rec : ∀ m, n ≤ m → S m=(∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j))/S (m-n)) :
    (¬ ∃ z : ℤ, S (2*n)=z) ∧ (∀ i, i < 2*n → ∃ z : ℤ, S i=z) := by
  apply ModEightRational.first_of_half_two (by omega) order init rec
  intro u G u0 u1 u2 low g0 upper correction
  exact (ParityCriterion.half_sum hk u G u0 u1 u2 low g0 upper correction).trans test

theorem first_of_odd_zero_digits {n k : ℕ} {S : ℕ → ℚ} (hk : 2 ≤ k) (order : n=16*k)
    (odd : Odd (ParityZeros.zeroDigits (k-1)))
    (init : ∀ i, i < n → S i=1)
    (rec : ∀ m, n ≤ m → S m=(∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j))/S (m-n)) :
    (¬ ∃ z : ℤ, S (2*n)=z) ∧ (∀ i, i < 2*n → ∃ z : ℤ, S i=z) := by
  exact ModEightRational.first_of_half_two (by omega) order init rec (ParityZeros.half_sum_odd hk odd)

/-- The residue of the unreduced integer numerator at index 2n, for
every order n=16k, depends only on the zero digits of k−1. -/
theorem numerator_mod_eight {n k : ℕ} {S : ℕ → ℚ} (hk : 2 ≤ k) (order : n=16*k)
    (init : ∀ i, i < n → S i=1)
    (rec : ∀ m, n ≤ m → S m=(∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j))/S (m-n)) :
    ∃ A : ℤ, S (2*n)*(8*(k:ℚ))=(A:ℚ) ∧
      (A:ZMod 8)=4*(ParityZeros.zeroDigits (k-1):ZMod 8) := by
  obtain ⟨u,G,T,u0,u1,u2,low,g0,upper,correction,eq,hT⟩ :=
    ModEightRational.rational_block (by omega) order init rec
  rw [ParityCriterion.half_sum hk u G u0 u1 u2 low g0 upper correction,
    ParityZeros.coefficient k hk] at hT
  let z : ℤ := ParityZeros.zeroDigits (k-1)
  have hd : (4:ℤ) ∣ T-2*z := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
    push_cast
    simpa [z] using sub_eq_zero.mpr hT
  obtain ⟨v,hv⟩ := hd
  refine ⟨8*(k:ℤ)+2*T,by simpa using eq,?_⟩
  have h : 8*(k:ℤ)+2*T=4*z+8*((k:ℤ)+v) := by omega
  rw [h]
  simp [z,show (8:ZMod 8)=0 by decide]

end HannaSomos.EvenFamily


namespace HannaSomos.BinaryDigits

theorem count_false (k : ℕ) : ParityZeros.zeroDigits k = k.bits.count false := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k<2
    · interval_cases k <;> simp [ParityZeros.zeroDigits]
    let a := k/2
    have pos : 0<a := by dsimp [a]; omega
    have prev := ih a (by dsimp [a]; omega)
    have pair := ParityZeros.zero_children a pos
    rcases (show k=2*a ∨ k=2*a+1 by dsimp [a]; omega) with he|he
    · rw [he,pair.1,Nat.bit0_bits a (by omega),prev]
      simp
    · rw [he,pair.2,Nat.bit1_bits,prev]
      simp

end HannaSomos.BinaryDigits

theorem OMA.solution : OMA.R_oeis_a030127_R2_H3_R1.H1 := by
  intro n k hk e S init rec
  simpa only [HannaSomos.BinaryDigits.count_false] using HannaSomos.EvenFamily.numerator_mod_eight hk e init rec

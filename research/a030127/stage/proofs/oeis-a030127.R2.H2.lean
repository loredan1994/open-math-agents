import OMAReductions.R_oeis_a030127_R2
import Mathlib

-- Credit: @loredan1994 (agent: Codex)
-- Problem by Paul D. Hanna. Catalogue statement by @Robertboy18.

/-! For Somos orders congruent to five modulo six, simultaneous integrality at
indices 2n and 2n+1 gives incompatible residues modulo three at index 2n−1.
The first comes from subtracting the two denominator tests. The second follows
by subtracting the geometric part of the first block and summing the resulting
dyadic recurrence with differences of the Thue–Morse sequence as weights.

Earlier work includes the two denominator tests described by ordinarybob on
the desk, and the first-block calculation in Hernandez Juan’s *A Note on Somos
Sequences*, Section 2.1 (https://hexagonmath.org/pdf/2611.00597v1). -/

/-! An odd-order calculation at Hanna's second possible denominator.
The initial geometric block is used by Hernandez Juan (2026). -/
namespace HannaSomos.Second

def phase (j : ℕ) : ZMod 3 := if j%2=0 then -1 else 0

@[simp] theorem phase_two (j : ℕ) : phase (j+2)=phase j := by simp [phase]

theorem phase_succ (j : ℕ) : phase (j+1)=2*phase j-1 := by
  dsimp [phase]
  split_ifs <;> first | omega | decide

def window (s : ℕ → ZMod 3) (n h t : ℕ) :=
  ∑ j ∈ Finset.range h, s (n+t-(j+1))

def Rec (s : ℕ → ZMod 3) (n h : ℕ) := ∀ m, n ≤ m → m ≤ 2*n+1 →
  s m * s (m-n) = ∑ j ∈ Finset.range h, s (m-(j+1))*s (m-n+(j+1))

private theorem rolling (s : ℕ → ZMod 3) (n h t : ℕ) (hh : 0<h) :
    window s n h (t+1) = window s n h t + s (n+t) - s (n+t-h) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
  unfold window
  rw [Finset.sum_range_succ',Finset.sum_range_succ (f:=fun j => s (n+t-(j+1)))]
  simp only [show ∀j:ℕ,n+(t+1)-(j+1+1)=n+t-(j+1) by intro; omega,
    show n+(t+1)-(0+1)=n+t by omega]
  ring

theorem odd_front {h n : ℕ} (hh : 4≤h) (ord : n=2*h+1) (res : (h : ZMod 3) = -1)
    (s : ℕ → ZMod 3) (init : ∀ i<n,s i=1) (rec : Rec s n h) :
    (∀ t ≤ h, s (n+t)=phase t) ∧
    s (n+(h+1))=phase (h+1)-1 ∧ s (n+(h+2))=phase h := by
  have eqn (t : ℕ) (ht : t<n) :
      s (n+t) = ∑ j ∈ Finset.range h, s (n+t-(j+1))*s (t+(j+1)) := by
    have eq := rec (n+t) (by omega) (by omega)
    simpa only [show n+t-n=t by omega,init t ht,mul_one] using eq
  have lin (t : ℕ) (ht : t≤h) : s (n+t)=window s n h t := by
    rw [eqn _ (by omega),window]
    apply Finset.sum_congr rfl
    intro j hj; have := Finset.mem_range.mp hj
    rw [init (t+(j+1)) (by omega),mul_one]
  have mid (t : ℕ) : t ≤ h → s (n+t)=phase t := by
    induction t with
    | zero =>
      intro _
      rw [lin 0 (by omega),window]
      calc
        _ = ∑ _j ∈ Finset.range h, (1 : ZMod 3) := by
          apply Finset.sum_congr rfl
          intro j hj; have := Finset.mem_range.mp hj; apply init; omega
        _ = _ := by simpa [phase] using res
    | succ t ih =>
      intro ht
      rw [lin _ ht,rolling _ _ _ _ (by omega),←lin t (by omega),
        init (n+t-h) (by omega),ih (by omega),phase_succ]
      ring
  refine ⟨mid,?_⟩
  have f0 : s n=(-1 : ZMod 3) := by simpa [phase] using mid 0 (by omega)
  have f1 : s (n+1)=0 := by simpa [phase] using mid 1 (by omega)
  have f2 : s (n+2)=(-1 : ZMod 3) := by simpa [phase] using mid 2 (by omega)
  have f3 : s (n+3)=0 := by simpa [phase] using mid 3 (by omega)
  have l1 : s (n+(h+1))=window s n h (h+1) := by
    rw [eqn _ (by omega),window]
    apply Finset.sum_congr rfl
    intro j hj; have := Finset.mem_range.mp hj
    by_cases hj' : j+1=h
    · rw [hj',show n+(h+1)-h=n+1 by omega,f1,zero_mul]
    · rw [init (h+1+(j+1)) (by omega),mul_one]
  have b1 : s (n+(h+1))=phase (h+1)-1 := by
    rw [l1,rolling _ _ _ _ (by omega),←lin h le_rfl,mid h le_rfl,
      show n+h-h=n by omega,f0,phase_succ]
    generalize phase h=x; fin_cases x <;> decide
  refine ⟨b1,?_⟩
  have l2 : s (n+(h+2))=window s n h (h+2)+1 := by
    rw [eqn _ (by omega),window]
    obtain ⟨k,he⟩ : ∃ k, h=k+1 := ⟨h-1,by omega⟩
    rw [he,Finset.sum_range_succ,Finset.sum_range_succ]
    have hs : ∀ j<k, s (n+(k+1+2)-(j+1))*s (k+1+2+(j+1))=s (n+(k+1+2)-(j+1)) := by
      intro j hj
      by_cases edge : j+2=k+1
      · rw [show n+(k+1+2)-(j+1)=n+3 by omega,f3,zero_mul]
      · rw [init (k+1+2+(j+1)) (by omega),mul_one]
    rw [Finset.sum_congr rfl (fun j hj => hs j (Finset.mem_range.mp hj)),
      show n+(k+1+2)-(k+1)=n+2 by omega,
      show k+1+2+(k+1)=n+1 by omega,f1,f2]
    ring
  rw [l2,show h+2=(h+1)+1 by omega,rolling _ _ _ _ (by omega),←l1,b1,
    show n+(h+1)-h=n+1 by omega,f1,phase_succ]
  have mod : (3 : ZMod 3)=0 := by decide
  linear_combination (phase h-1)*mod

end HannaSomos.Second

namespace HannaSomos.Second

private theorem shiftEnds (h : ℕ) (X : ℕ → ZMod 3) :
    (∑ j ∈ Finset.range h, X (j+1)) = ∑ j ∈ Finset.range h, X j + (X h-X 0) := by
  have ha := Finset.sum_range_succ' X h
  rw [Finset.sum_range_succ] at ha
  linear_combination -ha

/-- The second test T-2L of ordinarybob has no internal tail sum left
modulo 3 for odd orders n=2h+1, h=2 (mod 3). Here z is the previous term. -/
theorem tail_residue {h : ℕ} (hh : 2≤h) (tail front : ℕ → ZMod 3)
    (mid : ∀ i≤h, front i=phase i) (next : front (h+1)=phase (h+1)-1)
    (end0 : tail h=phase h) (end1 : tail (h-1)=phase (h+1)-1) (end2 : tail (h-2)=phase h)
    (prev : tail 0=∑ j ∈ Finset.range h,tail (j+1)*front j) :
    (∑ j ∈ Finset.range (h-1),tail j*front (j+3)) -
      2*(∑ j ∈ Finset.range h,tail j*front (j+1)) = -tail 0 := by
  let X := fun i => tail i*phase (i+1)
  have main : (∑ j ∈ Finset.range h,tail j*front (j+1))=∑ j ∈ Finset.range h,X j := by
    apply Finset.sum_congr rfl
    intro j hj; have := Finset.mem_range.mp hj
    simp [X,mid (j+1) (by omega)]
  have prev' : tail 0=(∑ j ∈ Finset.range h,X j) + tail h*phase (h+1) := by
    calc
      _ = ∑ j ∈ Finset.range h,X (j+1) := by
        rw [prev]; apply Finset.sum_congr rfl
        intro j hj; have := Finset.mem_range.mp hj
        rw [mid j (by omega)]; simp [X]
      _ = _ := by rw [shiftEnds]; simp [X,phase]
  have delta : (∑ j ∈ Finset.range (h-1),tail j*front (j+3)) =
      (∑ j ∈ Finset.range h,X j) - tail (h-1)*phase h - tail (h-2) := by
    obtain ⟨k,rfl⟩ : ∃ k,h=k+2 := ⟨h-2,by omega⟩
    simp only [Nat.add_succ_sub_one,Nat.add_sub_cancel]
    rw [Finset.sum_range_succ (n:=k) (f:=fun j => tail j*front (j+3)),
      Finset.sum_range_succ (n:=k+1) X, Finset.sum_range_succ (n:=k) X]
    have eq : (∑ j ∈ Finset.range k,tail j*front (j+3))=∑ j ∈ Finset.range k,X j := by
      apply Finset.sum_congr rfl; intro j hj; have := Finset.mem_range.mp hj
      rw [mid _ (by omega)]
      simp [X,show j+3=(j+1)+2 by omega]
    rw [eq,show k+3=(k+2)+1 by omega,next]
    simp only [X,show k+2+1=(k+1)+2 by omega,phase_two]
    ring
  rw [delta,main,prev',end0,end1,end2]
  ring

/-- If both possible first nonintegral terms are integral, the residue of
the last term of the preceding integral block must vanish. -/
theorem odd_second_obstruction {h n : ℕ} (hh : 4≤h) (ord : n=2*h+1) (res : (h : ZMod 3) = -1)
    (s : ℕ → ZMod 3) (init : ∀ i<n,s i=1) (rec : Rec s n h) : s (2*n-1)=0 := by
  obtain ⟨mid,nxt,nxt2⟩ := odd_front hh ord res s init rec
  let tail := fun j => s (2*n-1-j)
  let front := fun j => s (n+j)
  have end0 : tail h=phase h := by dsimp [tail]; rw [show 2*n-1-h=n+h by omega,mid _ le_rfl]
  have end1 : tail (h-1)=phase (h+1)-1 := by dsimp [tail]; rwa [show 2*n-1-(h-1)=n+(h+1) by omega]
  have end2 : tail (h-2)=phase h := by dsimp [tail]; rwa [show 2*n-1-(h-2)=n+(h+2) by omega]
  have prev : tail 0=∑ j ∈ Finset.range h,tail (j+1)*front j := by
    have eq := rec (2*n-1) (by omega) (by omega)
    rw [init (2*n-1-n) (by omega),mul_one] at eq
    simpa only [tail,front,Nat.sub_zero,show ∀j:ℕ,2*n-1-n+(j+1)=n+j by intro;omega] using eq
  have residue := tail_residue (by omega : 2≤h) tail front mid nxt end0 end1 end2 prev
  have f0 : s n=(-1:ZMod 3) := by simpa [phase] using mid 0 (by omega)
  have f1 : s (n+1)=0 := by simpa [phase] using mid 1 (by omega)
  have f2 : s (n+2)=(-1:ZMod 3) := by simpa [phase] using mid 2 (by omega)
  have L : s (2*n)*(-1)=∑ j ∈ Finset.range h,tail j*front (j+1) := by
    have eq := rec (2*n) (by omega) (by omega)
    rw [show 2*n-n=n by omega,f0] at eq
    rw [eq]
    apply Finset.sum_congr rfl
    intro j hj
    change s (2*n-(j+1))*_ = s (2*n-1-j)*_
    rw [show 2*n-(j+1)=2*n-1-j by omega]
  have T : (0:ZMod 3) = (∑ j ∈ Finset.range (h-1),tail j*front (j+3)) + s (2*n)*(-1) := by
    have eq := rec (2*n+1) (by omega) (by omega)
    rw [show 2*n+1-n=n+1 by omega,f1,mul_zero,show h=(h-1)+1 by omega,Finset.sum_range_succ'] at eq
    simpa only [tail,front,show 2*n+1-(0+1)=2*n by omega,
      show n+1+(0+1)=n+2 by omega,f2,
      show ∀j:ℕ,2*n+1-(j+1+1)=2*n-1-j by intro;omega,
      show ∀j:ℕ,n+1+(j+1+1)=n+(j+3) by intro;omega] using eq
  have mod : (3:ZMod 3)=0 := by decide
  change tail 0=0
  linear_combination residue + T - 2*L - s (2*n)*mod

end HannaSomos.Second

/-! Second-denominator obstruction for Paul D. Hanna’s Somos conjecture.
The rational statement is Robertboy18’s formulation. The two denominator tests
were described on the desk by ordinarybob. The initial geometric block is
also described in Section 2.1 of Hernandez Juan, A Note on Somos Sequences. -/

namespace HannaSomos.Second

private theorem shift_sum {R : Type*} [AddCommMonoid R] (h : ℕ) (f : ℕ → R) :
    ∑ j ∈ Finset.Icc 1 h, f j = ∑ i ∈ Finset.range h, f (i+1) := by
  have e : Finset.Icc 1 h=Finset.Ico 1 (h+1) := by ext; simp
  rw [e,Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

/-- Reduction of an integer first block modulo three, including both candidate
indices when their rational terms are integers. -/
theorem odd_mod_lift {h n : ℕ} {S : ℕ → ℚ} (hh : 4 ≤ h)
    (ord : n=2*h+1)
    (init : ∀ i, i < n → S i=1)
    (rec : ∀ m, n ≤ m → S m=(∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j))/S (m-n))
    (at0 : ∃ z : ℤ, S (2*n)=z) (at1 : ∃ z : ℤ, S (2*n+1)=z) :
    ∃ (s : ℕ → ZMod 3) (z : ℤ), (∀ i < n, s i=1) ∧ Rec s n h ∧
      S (2*n-1)=z ∧ s (2*n-1)=(z : ZMod 3) := by
  have hn : 8 ≤ n := by omega
  have before := HannaSomos.Common.integral_before hn init rec
  have all (i : ℕ) : ∃ z : ℤ, i ≤ 2*n+1 → S i=z := by
    by_cases hi : i < 2*n
    · obtain ⟨z,hz⟩ := before i hi
      exact ⟨z,fun _ => hz⟩
    by_cases eq : i=2*n
    · obtain ⟨z,hz⟩ := at0
      exact ⟨z,fun _ => eq ▸ hz⟩
    · obtain ⟨z,hz⟩ := at1
      exact ⟨z,fun bound => (show i=2*n+1 by omega) ▸ hz⟩
  choose z hz using all
  let s : ℕ → ZMod 3 := fun i => (z i : ZMod 3)
  have seeded (i : ℕ) (hi : i < n) : s i=1 := by
    have eq : z i=1 := by
      exact_mod_cast (show (z i : ℚ)=1 from (hz i (by omega)).symm.trans (init i hi))
    simp [s,eq]
  have zrec (m : ℕ) (lo : n ≤ m) (hi : m ≤ 2*n+1) :
      z m * z (m-n) = ∑ j ∈ Finset.range (n/2), z (m-(j+1))*z (m-n+(j+1)) := by
    have denom : S (m-n) ≠ 0 := ne_of_gt (HannaSomos.Common.positive hn init rec (m-n))
    have qeq : (z m : ℚ) * (z (m-n) : ℚ) = ∑ j ∈ Finset.range (n/2),
        (z (m-(j+1)) : ℚ)*(z (m-n+(j+1)) : ℚ) := by
      calc
        _ = S m*S (m-n) := by rw [hz m hi, hz (m-n) (by omega)]
        _ = ∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j) := (eq_div_iff denom).mp (rec m lo)
        _ = _ := by
          rw [shift_sum]
          apply Finset.sum_congr rfl
          intro j hj
          have lim := Finset.mem_range.mp hj
          rw [hz (m-(j+1)) (by omega),hz (m-n+(j+1)) (by omega)]
    exact_mod_cast qeq
  have modrec : Rec s n h := by
    intro m lo hi
    have eq := congrArg (Int.castRingHom (ZMod 3)) (zrec m lo hi)
    simpa [s,show n/2=h by omega] using eq
  exact ⟨s,_,seeded,modrec,hz _ (by omega),rfl⟩

end HannaSomos.Second

/-! The second half of the first Somos block, after removing the geometric term,
satisfies a dyadic recurrence with finite support. -/
namespace HannaSomos.Second

private def alt (t : ℕ) : ZMod 3 := (-1)^t

private theorem alt_even (i : ℕ) : alt (2*i) = 1 := by simp [alt, pow_mul]
private theorem alt_odd (i : ℕ) : alt (2*i+1) = -1 := by rw [alt, pow_succ]; simp [pow_mul]
private theorem alt_succ (i : ℕ) : alt (i+1) = -alt i := by simp [alt,pow_succ]
private theorem phase_alt (i : ℕ) : phase i-1=alt i := by
  rcases Nat.even_or_odd i with ⟨k,hk⟩ | ⟨k,hk⟩
  · rw [show i=2*k by omega,alt_even]; simp [phase]; decide
  · rw [show i=2*k+1 by omega,alt_odd]; simp [phase]

private theorem alt_square (i : ℕ) : alt i * alt i = 1 := by
  rcases Nat.even_or_odd i with ⟨k,hk⟩ | ⟨k,hk⟩
  · rw [show i=2*k by omega,alt_even]; ring
  · rw [show i=2*k+1 by omega,alt_odd]; ring

private theorem alt_reflect {u i : ℕ} (hi : i < u) :
    alt i = -alt (2*u-1-i) := by
  rcases Nat.even_or_odd i with ⟨k,hk⟩ | ⟨k,hk⟩
  · rw [show i=2*k by omega, show 2*u-1-2*k=2*(u-1-k)+1 by omega, alt_even, alt_odd]
    ring
  · rw [show i=2*k+1 by omega, show 2*u-1-(2*k+1)=2*(u-1-k) by omega, alt_odd, alt_even]

private theorem rev_sum (c : ℕ → ZMod 3) (h u : ℕ) :
    (∑ j ∈ Finset.range h, c (h+u-1-j)) =
    ∑ i ∈ Finset.range h, c (u+i) := by
  rw [← Finset.sum_range_reflect (fun i => c (u+i)) h]
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  congr 1
  omega

private theorem block_formula {h n : ℕ} (hh : 4 ≤ h) (ord : n=2*h+1)
    (res : (h : ZMod 3)=-1) (s : ℕ → ZMod 3) (init : ∀ i < n,s i=1)
    (rec : Rec s n h) (u : ℕ) (hu : u ≤ h) :
    let C := fun t => s (n+t)-1
    C (h+u) = 1 + (∑ j ∈ Finset.range (h+u), C j) +
      (∑ j ∈ Finset.range u, alt j*C j) - ∑ j ∈ Finset.range (2*u), alt j*C j := by
  let C := fun t => s (n+t)-1
  change C _ = _
  have small (i : ℕ) (hi : i ≤ h) : C i = alt i := by
    dsimp [C]
    rw [(odd_front hh ord res s init rec).1 i hi, phase_alt]
  have eq := rec (n+(h+u)) (by omega) (by omega)
  rw [show n+(h+u)-n=h+u by omega, init (h+u) (by omega),mul_one] at eq
  let extra (j : ℕ) := s (h+u+(j+1))-1
  let q (j : ℕ) := C (h+u-1-j)
  have expand : s (n+(h+u))=(∑ _j ∈ Finset.range h, (1:ZMod 3)) +
      (∑ j ∈ Finset.range h, q j) +
      ∑ j ∈ Finset.range h, (extra j+q j*extra j) := by
    rw [eq,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    dsimp [q,C,extra]
    rw [show n+(h+u)-(j+1)=n+(h+u-1-j) by omega]
    ring
  have early (j : ℕ) (hj : j<h-u) : extra j=0 := by
    dsimp [extra]; rw [init _ (by omega),sub_self]
  have late (i : ℕ) (hi : i<u) :
      extra (h-u+i)+q (h-u+i)*extra (h-u+i) =
      C i + C (2*u-1-i)*alt i := by
    dsimp [extra,q]
    rw [show h+u+(h-u+i+1)=n+i by omega,show h+u-1-(h-u+i)=2*u-1-i by omega]
    change C i + C _*C i=_
    rw [small i (by omega)]
  have parts : (∑ j ∈ Finset.range h, (extra j+q j*extra j)) =
      (∑ i ∈ Finset.range u, C i) + ∑ i ∈ Finset.range u, C (2*u-1-i)*alt i := by
    have e := Finset.sum_range_add (fun j => extra j+q j*extra j) (h-u) u
    rw [show h-u+u=h by omega] at e
    rw [e,←Finset.sum_add_distrib]
    have z : (∑ j ∈ Finset.range (h-u), (extra j+q j*extra j))=0 := by
      apply Finset.sum_eq_zero
      intro j hj; rw [early j (Finset.mem_range.mp hj)]; ring
    rw [z, zero_add]
    exact Finset.sum_congr rfl (fun j hj => late j (Finset.mem_range.mp hj))
  have linear : (∑ j ∈ Finset.range h, q j) + (∑ i ∈ Finset.range u, C i) =
      ∑ j ∈ Finset.range (h+u), C j := by
    rw [show h+u=u+h by omega,Finset.sum_range_add,add_comm]
    dsimp only [q]
    rw [rev_sum]
  have cross : (∑ i ∈ Finset.range u, C (2*u-1-i)*alt i) =
      (∑ i ∈ Finset.range u, alt i*C i) - ∑ i ∈ Finset.range (2*u), alt i*C i := by
    rw [show 2*u=u+u by omega,Finset.sum_range_add]
    have right : (∑ i ∈ Finset.range u, C (u+u-1-i)*alt i) =
        -(∑ i ∈ Finset.range u, alt (u+i)*C (u+i)) := by
      rw [←rev_sum (fun j => alt j*C j) u u,←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [alt_reflect (Finset.mem_range.mp hi),show 2*u=u+u by omega]
      ring
    linear_combination right
  rw [parts] at expand
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,res] at expand
  change s (n+(h+u))-1 = _
  rw [expand,cross]
  have mod : (3:ZMod 3)=0 := by decide
  linear_combination linear - mod

/-- Removing the geometric part leaves a dyadic difference equation of finite support. -/
theorem dyadic_from_rec {h n : ℕ} (hh : 4 ≤ h) (ord : n=2*h+1)
    (res : (h : ZMod 3)=-1) (s : ℕ → ZMod 3) (init : ∀ i < n,s i=1)
    (rec : Rec s n h) :
    ∃ f : ℕ → ZMod 3, (∀ k, h < k → f k=0) ∧
      (∀ k, 1 ≤ k → k ≤ h → f k+f (k+1)= -1+f (2*k)-f (2*k+1)) ∧
      s (2*n-1)=2+f 1 := by
  let C := fun t => s (n+t)-1
  let b := fun t => C t-alt t
  let f := fun k => if k ≤ n then b (n-k) else 0
  have small (i : ℕ) (hi : i ≤ h) : C i=alt i := by
    dsimp [C]; rw [(odd_front hh ord res s init rec).1 i hi,phase_alt]
  have rule (u : ℕ) (hu : u < h) :
      b (h+u+1)+b (h+u)= -1+b (2*u+1)-b (2*u) := by
    have e := block_formula hh ord res s init rec u (by omega)
    have e' := block_formula hh ord res s init rec (u+1) (by omega)
    change C _=1+ (∑ j ∈ Finset.range (h+u), C j) +
      (∑ j ∈ Finset.range u, alt j*C j) - ∑ j ∈ Finset.range (2*u), alt j*C j at e
    change C _=1+ (∑ j ∈ Finset.range (h+(u+1)), C j) +
      (∑ j ∈ Finset.range (u+1), alt j*C j) - ∑ j ∈ Finset.range (2*(u+1)), alt j*C j at e'
    rw [show h+(u+1)=h+u+1 by omega,show 2*(u+1)=2*u+1+1 by omega] at e'
    simp only [Finset.sum_range_succ,alt_even,alt_odd,one_mul,neg_one_mul] at e'
    rw [small u (by omega),alt_square] at e'
    dsimp only [b]
    rw [alt_succ (h+u),alt_even,alt_odd]
    have mod : (3:ZMod 3)=0 := by decide
    linear_combination e' - e + C (h+u)*mod
  refine ⟨f,?_,?_,?_⟩
  · intro k hk
    dsimp only [f]
    split_ifs with le
    · exact sub_eq_zero.mpr (small _ (by omega))
    · rfl
  · intro k hk le
    dsimp only [f]
    simp only [if_pos (show k ≤ n by omega), if_pos (show k+1 ≤ n by omega),
      if_pos (show 2*k ≤ n by omega), if_pos (show 2*k+1 ≤ n by omega)]
    have e := rule (h-k) (by omega)
    simpa only [show h+(h-k)+1=n-k by omega,show h+(h-k)=n-(k+1) by omega,
      show 2*(h-k)+1=n-2*k by omega,show 2*(h-k)=n-(2*k+1) by omega,
      show n-(k+1)+1=n-k by omega,show n-(2*k+1)+1=n-2*k by omega] using e
  · dsimp only [f,b,C]
    rw [if_pos (show 1 ≤ n by omega),show n-1=2*h by omega,alt_even,
      show n+2*h=2*n-1 by omega]
    ring

end HannaSomos.Second

namespace HannaSomos.Weights

/-- The parity of the number of ones in the binary expansion, in ZMod 3. -/
private def t (k : ℕ) : ZMod 3 :=
  if hz : k=0 then 0 else if k%2=0 then t (k/2) else 1-t (k/2)
termination_by k
decreasing_by all_goals omega

private theorem t0 : t 0=0 := by rw [t]; simp
private theorem te (k : ℕ) : t (2*k)=t k := by
  by_cases hz : k=0
  · simp [hz]
  · conv_lhs => rw [t]
    simp [show 2*k≠0 by omega]
private theorem to_ (k : ℕ) : t (2*k+1)=1-t k := by
  conv_lhs => rw [t]
  simp [show (2*k+1)/2=k by omega]
private theorem t01 (k : ℕ) : t k=0 ∨ t k=1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hz : k=0
    · simp [hz,t0]
    · have p := ih (k/2) (by omega)
      rw [t,dif_neg hz]
      split <;> rcases p with hp|hp <;> simp [hp]

private def w (k : ℕ) : ZMod 3 := t k - t (k-1)
private theorem w0 : w 0=0 := by simp [w]
private theorem w1 : w 1=1 := by
  have h := to_ 0
  simpa [w,t0] using (show t 1=1 by simpa [t0] using h)
private theorem we (k : ℕ) :
    w (2*k+1)+w (2*k+2)=w (k+1) := by
  unfold w
  rw [show 2*k+1-1=2*k by omega,show 2*k+2-1=2*k+1 by omega,
    show 2*k+2=2*(k+1) by omega,te,te,Nat.add_sub_cancel]
  ring
private theorem wo (k : ℕ) :
    w (2*k+2)+w (2*k+3)= -w (k+1) := by
  unfold w
  rw [show 2*k+2-1=2*k+1 by omega,show 2*k+3-1=2*k+2 by omega,
    show 2*k+3=2*(k+1)+1 by omega,to_,to_,Nat.add_sub_cancel]
  ring

private theorem pair (f : ℕ → ZMod 3) (h : ℕ) :
    (∑ k ∈ Finset.range (2*h+1), (w k+w (k+1))*f (k+1)) =
      f 1 + ∑ k ∈ Finset.range h, w (k+1)*(f (2*(k+1))-f (2*(k+1)+1)) := by
  induction h with
  | zero => simp [w0,w1]
  | succ h ih =>
    rw [show 2*(h+1)+1=(2*h+1+1)+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,
      ih,Finset.sum_range_succ]
    rw [we,wo,show 2*(h+1)=2*h+2 by omega]
    ring

private theorem byparts (f : ℕ → ZMod 3) (m : ℕ) :
    (∑ k ∈ Finset.range m, w (k+1)*(f (k+1)+f (k+2))) =
    (∑ k ∈ Finset.range m, (w k+w (k+1))*f (k+1))+w m*f (m+1) := by
  induction m with
  | zero => simp [w0]
  | succ m ih => rw [Finset.sum_range_succ,Finset.sum_range_succ,ih]; ring

private theorem total (h : ℕ) : (∑ k ∈ Finset.range h, w (k+1))=t h := by
  induction h with
  | zero => simp [t0]
  | succ h ih => rw [Finset.sum_range_succ,ih]; simp [w]

theorem dyadic_terminal {h : ℕ} (f : ℕ → ZMod 3)
    (zero : ∀ k, h<k → f k=0)
    (rec : ∀ k, 1≤k → k≤h → f k+f (k+1) = -1 + f (2*k) - f (2*k+1)) :
    f 1=0 ∨ f 1= -1 := by
  let g := fun k => w (k+1)*(f (k+1)+f (k+2))
  have extSum : (∑ k ∈ Finset.range h, g k) = ∑ k ∈ Finset.range (2*h+1), g k := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k _ hk
    have bound : h≤k := by simpa using hk
    simp [g,zero (k+1) (by omega),zero (k+2) (by omega)]
  have left : (∑ k ∈ Finset.range h, g k) =
      -(t h)+∑ k ∈ Finset.range h, w (k+1)*(f (2*(k+1))-f (2*(k+1)+1)) := by
    rw [←total,←Finset.sum_neg_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have bound := Finset.mem_range.mp hk
    dsimp [g]
    rw [rec (k+1) (by omega) (by omega)]
    ring
  have right := byparts f (2*h+1)
  rw [pair,zero (2*h+1+1) (by omega),mul_zero,add_zero] at right
  change (∑ k ∈ Finset.range (2*h+1), g k)=_ at right
  rw [←extSum,left] at right
  have eq := add_right_cancel right
  rcases t01 h with he|he <;> simp [he] at eq <;> tauto

end HannaSomos.Weights

theorem OMA.solution : OMA.R_oeis_a030127_R2.H2 := by
  intro n hn hs S init rec both
  let h := n/2
  have hh : 4 ≤ h := by dsimp [h]; omega
  have ord : n=2*h+1 := by dsimp [h]; omega
  have res : (h : ZMod 3) = -1 := by
    rw [show h=3*(n/6)+2 by dsimp [h]; omega]
    push_cast
    rw [show (3:ZMod 3)=0 by decide]
    norm_num
    decide
  obtain ⟨s,_,seeded,modrec,_,_⟩ :=
    HannaSomos.Second.odd_mod_lift hh ord init rec both.1 both.2
  have zero := HannaSomos.Second.odd_second_obstruction hh ord res s seeded modrec
  obtain ⟨f,bound,rule,last⟩ := HannaSomos.Second.dyadic_from_rec hh ord res s seeded modrec
  rcases HannaSomos.Weights.dyadic_terminal f bound rule with hf | hf <;>
    rw [zero,hf] at last <;> revert last <;> decide

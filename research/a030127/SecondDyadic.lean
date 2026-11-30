import SecondBlock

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

#print axioms dyadic_from_rec
end HannaSomos.Second

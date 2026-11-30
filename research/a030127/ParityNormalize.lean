import ParityImpulse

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

#print axioms normalized
end HannaSomos.ParityNormalize

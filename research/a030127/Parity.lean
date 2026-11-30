import Common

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

#print axioms even_rational_numerator
#print axioms even_prefix
#print axioms first_num_even
end HannaSomos.Parity

import TreeRounds

namespace Reachable.Natural
abbrev Frac := ℕ × ℕ
def val (u : Frac) : ℚ := (u.1 : ℚ) / (u.2 : ℚ)
def quotient (a b : ℕ) : Frac := if b = 0 then (0,1) else (a,b)

/-- Operations on ordinary nonnegative integer pairs. The product comparisons
are independent of the choice of representatives. -/
def ops (u v : Frac) : List Frac :=
  let l := u.1*v.2
  let r := v.1*u.2
  let d := u.2*v.2
  [(l+r,d),(u.1*v.1,d),quotient l r] ++
    if r ≤ l then [(l-r,d)] else []

theorem quotient_val (a b : ℕ) : val (quotient a b) = (a : ℚ)/b := by
  by_cases h : b = 0 <;> simp [quotient,h,val]

theorem val_pair (a b : ℕ) : val (a,b) = (a : ℚ)/b := rfl

theorem values (u v : Frac) (hu : 0 < u.2) (hv : 0 < v.2) (q : ℚ) :
    (∃ w ∈ ops u v, val w = q) ↔
    (q = val u + val v ∨ q = val u - val v ∨ q = val u * val v ∨ q = val u / val v) ∧ 0 ≤ q := by
  obtain ⟨a,b⟩ := u
  obtain ⟨c,d⟩ := v
  change 0 < b at hu
  change 0 < d at hv
  have hb : (0 : ℚ) < b := by exact_mod_cast hu
  have hd : (0 : ℚ) < d := by exact_mod_cast hv
  have hsum : ((a*d+c*b : ℕ) : ℚ) / ((b*d : ℕ) : ℚ) = (a:ℚ)/b+c/d := by
    push_cast; field_simp <;> ring
  have hmul : ((a*c : ℕ) : ℚ) / ((b*d : ℕ) : ℚ) = (a:ℚ)/b*(c/d) := by
    push_cast; ring
  have hdiv : ((a*d : ℕ) : ℚ) / ((c*b : ℕ) : ℚ) = (a:ℚ)/b/(c/d) := by
    push_cast; rw [div_div_eq_mul_div]; ring
  have hrel : (c:ℚ)/d ≤ (a:ℚ)/b ↔ c*b ≤ a*d := by
    rw [div_le_div_iff₀ hd hb]; norm_cast
  have hposA : 0 ≤ (a:ℚ)/b := by positivity
  have hposC : 0 ≤ (c:ℚ)/d := by positivity
  have hpos1 := add_nonneg hposA hposC
  have hpos2 := mul_nonneg hposA hposC
  have hpos3 := div_nonneg hposA hposC
  by_cases h : c*b ≤ a*d
  · have hsub : ((a*d-c*b : ℕ) : ℚ) / ((b*d : ℕ) : ℚ) = (a:ℚ)/b-c/d := by
      rw [Nat.cast_sub h]; push_cast; field_simp <;> ring
    have hpos4 := sub_nonneg.mpr (hrel.mpr h)
    simp only [ops, h, if_true, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, quotient_val,
      val_pair, hsum, hmul, hdiv, hsub]
    grind
  · have hneg := sub_neg.mpr (lt_of_not_ge (fun hh => h (hrel.mp hh)))
    simp only [ops, h, if_false, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, quotient_val,
      val_pair, hsum, hmul, hdiv]
    grind
end Reachable.Natural
#print axioms Reachable.Natural.values

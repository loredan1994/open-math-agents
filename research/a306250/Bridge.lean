import OMAStatements.S_oeis_a306250

namespace Sun306250
open OMA.S_oeis_a306250
def Q (x y z w : ℕ) : ℤ :=
  (x:ℤ)*(3*x+1)+(y:ℤ)*(3*y-1)+(z:ℤ)*(3*z+2)+(w:ℤ)*(3*w-2)

theorem count_pos (n : ℕ) : 0 < a n ↔ ∃ x y z w : ℕ, x*y*z=0 ∧ Q x y z w=n := by
  unfold a
  rw [Finset.card_pos]
  constructor
  · rintro ⟨⟨x,y,z,w⟩,h⟩
    exact ⟨x,y,z,w,(Finset.mem_filter.mp h).2⟩
  · rintro ⟨x,y,z,w,h,e⟩
    have term (u : ℕ) (b : ℤ) (lo : -2 ≤ b) : (u:ℤ)^2 ≤ u*(3*u+b) := by
      cases u with
      | zero => simp
      | succ u => push_cast; nlinarith [mul_nonneg (show (0:ℤ) ≤ u+1 by positivity) (show (0:ℤ) ≤ 2*u+(2+b) by omega)]
    have bounds := And.intro (term x 1 (by decide)) (And.intro (term y (-1) (by decide)) (And.intro (term z 2 (by decide)) (term w (-2) (by decide))))
    simp only [Int.add_neg_one, Int.reduceNeg] at bounds
    unfold Q at e
    have pick (u : ℕ) (hu : (u:ℤ)^2 ≤ n) : u < n.sqrt+1 := by
      have hh : u*u ≤ n := by exact_mod_cast (by simpa [pow_two] using hu : (u:ℤ)*u ≤ n)
      exact Nat.lt_succ_of_le (Nat.le_sqrt.mpr hh)
    refine ⟨⟨x,y,z,w⟩,Finset.mem_filter.mpr ⟨?_,h,e⟩⟩
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨pick x (by grind),pick y (by grind),pick z (by grind),pick w (by grind)⟩

/-- The two sphere equations retain the sign restrictions on the naturals. -/
def spheres (n : ℕ) : Prop :=
  (∃ (u : ℤ) (z w : ℕ), (6*u+1)^2+(6*(z:ℤ)+2)^2+(6*(w:ℤ)-2)^2=12*n+9) ∨
  (∃ x y w : ℕ, (6*(x:ℤ)+1)^2+(6*(y:ℤ)-1)^2+(6*(w:ℤ)-2)^2=12*n+6)

theorem pos_iff_spheres (n : ℕ) : 0<a n ↔ spheres n := by
  rw [count_pos]
  constructor
  · rintro ⟨x,y,z,w,h,e⟩
    unfold Q at e
    rcases mul_eq_zero.mp h with h|rfl
    · rcases mul_eq_zero.mp h with rfl|rfl
      · exact Or.inl ⟨-(y:ℤ),z,w,by push_cast at e; nlinarith⟩
      · exact Or.inl ⟨(x:ℤ),z,w,by push_cast at e; nlinarith⟩
    · exact Or.inr ⟨x,y,w,by push_cast at e; nlinarith⟩
  · rintro (⟨u,z,w,e⟩|⟨x,y,w,e⟩)
    · cases u with
      | ofNat x => change (6*(x:ℤ)+1)^2+_+_= _ at e; exact ⟨x,0,z,w,by simp,by unfold Q; push_cast at *; nlinarith⟩
      | negSucc y => exact ⟨0,y+1,z,w,by simp,by unfold Q; push_cast at *; simp [Int.negSucc_eq] at e; nlinarith⟩
    · exact ⟨x,y,0,w,by simp,by unfold Q; push_cast; nlinarith⟩
#print axioms pos_iff_spheres
theorem witness_62 : 0 < a 62 :=
  (pos_iff_spheres _).mpr (Or.inr ⟨3,3,2,by decide⟩)

theorem witness_82 : 0 < a 82 :=
  (pos_iff_spheres _).mpr (Or.inr ⟨1,5,2,by decide⟩)

theorem witness_405 : 0 < a 405 :=
  (pos_iff_spheres _).mpr (Or.inr ⟨4,11,1,by decide⟩)

#print axioms witness_405
end Sun306250

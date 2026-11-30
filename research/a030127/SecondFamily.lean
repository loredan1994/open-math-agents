import SecondRational
import SecondDyadic
import DyadicWeights

namespace HannaSomos.Second

/-- Paul D. Hanna's conjecture for the infinite family of orders congruent
to five modulo six. The binary parity recurrence in `DyadicWeights` rules
out integrality at both indices by determining the preceding residue. -/
theorem five_mod_six {n : ℕ} {S : ℕ → ℚ} (hn : 8 ≤ n) (hs : n%6=5)
    (init : ∀ i, i < n → S i=1)
    (rec : ∀ m, n ≤ m → S m=(∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j))/S (m-n)) :
    ∃ m : ℕ, (¬ ∃ z : ℤ, S m=z) ∧ (∀ i, i < m → ∃ z : ℤ, S i=z) ∧
      (Even m → m=2*n) ∧ (Odd m → m=2*n+1) := by
  let h := n/2
  have hh : 4 ≤ h := by dsimp [h]; omega
  have ord : n=2*h+1 := by dsimp [h]; omega
  have res : (h : ZMod 3) = -1 := by
    rw [show h=3*(n/6)+2 by dsimp [h]; omega]
    push_cast
    rw [show (3:ZMod 3)=0 by decide]
    norm_num
    decide
  have before := HannaSomos.Common.integral_before hn init rec
  by_cases at0 : ∃ z : ℤ, S (2*n)=z
  · refine ⟨2*n+1,?_,?_,?_,fun _ => rfl⟩
    · intro at1
      obtain ⟨s,z,seeded,modrec,_,_⟩ := odd_mod_lift hh ord init rec at0 at1
      have zero := odd_second_obstruction hh ord res s seeded modrec
      obtain ⟨f,bound,rule,last⟩ := dyadic_from_rec hh ord res s seeded modrec
      rcases HannaSomos.Weights.dyadic_terminal f bound rule with hf | hf <;>
        rw [zero,hf] at last <;> revert last <;> decide
    · intro i hi
      by_cases e : i=2*n
      · exact e ▸ at0
      · exact before i (by omega)
    · rintro ⟨v,hv⟩; omega
  · refine ⟨2*n,at0,before,fun _ => rfl,?_⟩
    rintro ⟨v,hv⟩; omega

#print axioms five_mod_six
end HannaSomos.Second

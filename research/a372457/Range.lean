import Least
import TenThousand
namespace Israel372457
open OMA.R_oeis_a372457_R2

theorem through_ten_thousand {n k : ℕ} (hn : 1 < n) (ht : n ≤ 10000)
    (hmin : IsLeast {k : ℕ | ∃ p : ℕ, Nat.Prime p ∧ p^n ∣ k^2+k+1} k) :
    7^n ∣ k^2+k+1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨p,hp,hd⟩ := hmin.1
  obtain ⟨r,hr,_,h7⟩ := roots_exist (prime := 7) (seed := 2) (correction := 4)
    (by decide) (by decide) (by decide) (by decide) i
  have small := (hmin.2 (show r ∈ _ from ⟨7, by decide, h7⟩)).trans_lt hr
  have mem := only_six_primes hn hp hd small
  by_cases early : i < 128
  · let sevens : Set ℕ := {j | 7^(i+1) ∣ j^2+j+1}
    have a := isLeast_csInf (s := sevens) ⟨r,h7⟩
    let others : Set ℕ := {j | p^(i+1) ∣ j^2+j+1}
    have b := isLeast_csInf (s := others) ⟨k,hd⟩
    have cmp := checked_prefix i p early mem
    have eq := le_antisymm (hmin.2 (show _ ∈ _ from ⟨7, by decide, a.1⟩))
      (cmp.trans (b.2 hd))
    exact eq ▸ a.1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hd
    · exact (excludes_13 (by omega) ht small hd).elim
    · exact (excludes_19 (by omega) ht small hd).elim
    · exact (excludes_31 (by omega) ht small hd).elim
    · exact (excludes_37 (by omega) ht small hd).elim
    · exact (excludes_43 (by omega) ht small hd).elim

theorem exception_window {C n k : ℕ} (hC : SPartBound C) (hn : 1 < n)
    (hm : IsLeast {k : ℕ | ∃ p : ℕ, Nat.Prime p ∧ p^n ∣ k^2+k+1} k)
    (bad : ¬ 7^n ∣ k^2+k+1) : 10000 < n ∧ 3^n ≤ C := by
  exact ⟨lt_of_not_ge (fun ht => bad (through_ten_thousand hn ht hm)),
    le_of_not_gt (fun h => bad (least_seven hC h hn hm))⟩

end Israel372457
#print axioms Israel372457.through_ten_thousand
#print axioms Israel372457.exception_window

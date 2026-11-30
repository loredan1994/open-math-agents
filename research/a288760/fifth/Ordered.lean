import Combine
namespace Reachable.Natural.Cert
open OMA.S_oeis_a288760
def good (i : ℕ) : Bool :=
  let a := readFrac i
  let b := readFrac (i+1)
  decide (0 < a.2 ∧ 0 < b.2 ∧ a.1 * b.2 < b.1 * a.2)

theorem increasing {i : ℕ} (h : good i = true) :
    val (readFrac i) < val (readFrac (i+1)) := by
  simp only [good,decide_eq_true_eq] at h
  rw [val,val, div_lt_div_iff₀ (by exact_mod_cast h.1) (by exact_mod_cast h.2.1)]
  exact_mod_cast h.2.2

theorem checked_count {n : ℕ}
    (h : Reps ((List.range (n+1)).map readFrac) (S 5))
    (g : ∀ i < n, good i = true) : a 5 = n+1 := by
  let f := fun i : Fin (n+1) => val (readFrac i.val)
  have mono : StrictMono f := Fin.strictMono_iff_lt_succ.mpr fun i => increasing (g i i.isLt)
  have eq : S 5 = Finset.univ.image f := by
    ext q
    rw [← h q, Finset.mem_image]
    constructor
    · rintro ⟨_,hw,hq⟩
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
      exact ⟨⟨j,List.mem_range.mp hj⟩,Finset.mem_univ _,hq⟩
    · rintro ⟨j,_,rfl⟩
      exact ⟨_,List.mem_map_of_mem (List.mem_range.mpr j.isLt),rfl⟩
  rw [a,eq,Finset.card_image_of_injective _ mono.injective,Finset.card_univ,Fintype.card_fin]
end Reachable.Natural.Cert
#print axioms Reachable.Natural.Cert.checked_count

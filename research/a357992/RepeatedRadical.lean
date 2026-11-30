import NoAdjacentPrefix
import NeighborCriterion
namespace Lag357992
open OMA.S_oeis_a357992
variable {a : ℕ → ℕ}

/-- If neither p nor any semiprime s*p was emitted before q was first
seen, then the same composite radical that introduces q previously emitted
its own multiple by p. Both outputs have exactly the stated cofactor. -/
theorem same_selector_for_neighbors (h : IsSeq a) {p q n : ℕ} (hp : p.Prime)
    (p5 : 5 ≤ p) (hq : q.Prime) (pq : p < q) (short : q < 2*p)
    (missing : ∀ i ≤ n+2, a i ≠ p)
    (noSemi : ∀ i ≤ n+2, ∀ s, s.Prime → a i ≠ s*p)
    (fresh : ∀ i ≤ n+2, ¬q ∣ a i) (div : q ∣ a (n+3)) :
    ∃ k < n, sel a h k = sel a h n ∧ ¬(sel a h n).Prime ∧ ¬p ∣ sel a h n ∧
      a (k+3) = sel a h n*p ∧ a (n+3) = sel a h n*q := by
  let r := sel a h n
  have late := first_factor_form h hq fresh div
  have pos : 0 < r := lt_trans (by decide) (sel_spec h n).1
  have cap : r*p < a (n+3) := late ▸ Nat.mul_lt_mul_of_pos_left pq pos
  obtain ⟨t,ht,et⟩ := smaller_seen h (sel_spec h n).2.2.2.2
    (Nat.mul_pos pos hp.pos) (dvd_mul_right r p) cap
  change a t = r*p at et
  have tt : 3 ≤ t := by
    have lb := Nat.le_mul_of_pos_left p pos
    by_contra! sm
    interval_cases t <;> simp [h.1,h.2.1,h.2.2.1] at et <;> omega
  obtain ⟨k,rfl⟩ : ∃ k, t=k+3 := ⟨t-3,by omega⟩
  have pd : p ∣ a (k+3) := et ▸ dvd_mul_left p r
  have fb := prefix_carrier_fallback h hp hq short missing noSemi fresh ht pd
  have cop : ¬p ∣ sel a h k := fun d => no_adjacent_prefix h hp hq short missing noSemi fresh
    (k+2) ht ⟨d.trans fb.2,pd⟩
  have form := cofactor_eq_before h hp hq.pos short (fun i hi => fresh i (by omega)) pd cop
  have same : sel a h k = r := Nat.eq_of_mul_eq_mul_right hp.pos (form.symm.trans et)
  refine ⟨k,by omega,same,?_,(by change ¬p ∣ r; rwa [← same]),et,late⟩
  intro prime
  exact noSemi (k+3) ht r prime et

end Lag357992
#print axioms Lag357992.same_selector_for_neighbors

import PrimeCriterion
import PrefixData
namespace PrimeGap378233
open OMA.S_oeis_a378233

theorem skipped_prime_requires_sandwich {t p q : ℕ} (tp : 0 < t) (hp : p.Prime)
    (hq : q.Prime) (pq : p < q) (eq : a t=q)
    (missing : ∀ j, 0 < j → j ≤ t → a j ≠ p) :
    ∃ u v k, u.Prime ∧ v.Prime ∧ 17 < u ∧ u < v ∧
      (∀ s, s.Prime → s < v → s ≤ u) ∧ k+5 ≤ t ∧
      (∀ j, 0 < j → j ≤ k+2 → ¬v ∣ a j) ∧
      a (k+3)=pick k*v ∧ u ∣ a (k+2) ∧ u ∣ a (k+4) := by
  obtain ⟨u,v,i,up,vp,uv,neighbors,ip,it,vi,miss⟩ := neighboring_defect tp hp hq pq eq missing
  have big : 17 < u := by
    by_contra! small
    have cert : ∀ r : Fin 18, r.val.Prime →
        ∃ j : Fin 73, 0 < j.val ∧ certified72.getD (j.val-1) 0 = r.val := by decide +kernel
    obtain ⟨j,jp,ej⟩ := cert ⟨u,by omega⟩ up
    have e : a j.val=u := (certified72_value jp (by omega)).trans ej
    have lt := small_prime_order jp ip (e ▸ up) (vi ▸ vp) (e ▸ small)
      (show a j.val < a i by rwa [e,vi])
    exact miss j.val jp lt.le e
  obtain ⟨k,kt,fresh,first,left,right⟩ := inversion_requires_sandwich up vp (by omega) uv neighbors ip vi miss
  exact ⟨u,v,k,up,vp,big,uv,neighbors,by omega,fresh,first,left,right⟩

end PrimeGap378233
#print axioms PrimeGap378233.skipped_prime_requires_sandwich

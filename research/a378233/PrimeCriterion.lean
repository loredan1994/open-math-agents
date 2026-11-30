import Sandwich
import Unbounded
namespace PrimeGap378233
open OMA.S_oeis_a378233

/-- Every selected prime either was a term already or is selected as a term
at this step. Hence the prime terms themselves are unbounded. -/
theorem picked_prime_occurs (k : ℕ) : ∃ j, 0 < j ∧ j ≤ k+3 ∧ a j=pick k := by
  by_cases seen : pick k ∈ terms k
  · obtain ⟨j,pos,b,eq⟩ := history_index seen
    exact ⟨j,pos,by omega,eq⟩
  · have spec := (output_spec k).2
    exact ⟨k+3,by omega,le_rfl,le_antisymm (spec.2 ⟨(output_spec k).1.pos,seen,dvd_refl _⟩)
      (Nat.le_of_dvd (all_pos _ (by omega)) spec.1.2.2)⟩

theorem prime_terms_unbounded (B : ℕ) : ∃ t, 0 < t ∧ (a t).Prime ∧ B < a t := by
  obtain ⟨k,gt⟩ := unbounded_pick B
  obtain ⟨t,tp,_,eq⟩ := picked_prime_occurs k
  exact ⟨t,tp,eq ▸ (output_spec k).1,eq ▸ gt⟩

/-- If a smaller prime is still missing at the appearance of some larger
prime as a term, there is already a consecutive pair with this defect.
No assumption of surjectivity is needed. -/
theorem neighboring_defect {t p q : ℕ} (tp : 0 < t) (hp : p.Prime)
    (hq : q.Prime) (pq : p < q) (eq : a t=q)
    (missing : ∀ i, 0 < i → i ≤ t → a i ≠ p) :
    ∃ u v i, u.Prime ∧ v.Prime ∧ u < v ∧ (∀ s, s.Prime → s < v → s ≤ u) ∧
      0 < i ∧ i ≤ t ∧ a i=v ∧ (∀ j, 0 < j → j ≤ i → a j ≠ u) := by
  classical
  let P := fun v => p < v ∧ v.Prime ∧ ∃ i, 0 < i ∧ i ≤ t ∧ a i=v
  have ex : ∃ v, P v := ⟨q,pq,hq,t,tp,le_rfl,eq⟩
  let v := Nat.find ex
  obtain ⟨pv,vp,i,ip,it,ei⟩ := Nat.find_spec ex
  change p < v at pv
  change v.Prime at vp
  change a i=v at ei
  let S := Nat.primesLE (v-1)
  have pin : p ∈ S := Nat.mem_primesLE.mpr ⟨by omega,hp⟩
  let u := S.max' ⟨p,pin⟩
  have uin : u ∈ S := S.max'_mem _
  obtain ⟨ub,up⟩ := Nat.mem_primesLE.mp (show u ∈ Nat.primesLE (v-1) from uin)
  have uv : u < v := by omega
  have pu : p ≤ u := S.le_max' p pin
  refine ⟨u,v,i,up,vp,uv,fun s sp low => S.le_max' s (Nat.mem_primesLE.mpr ⟨by omega,sp⟩),ip,it,ei,?_⟩
  intro j jp ji ej
  by_cases eu : p=u
  · exact missing j jp (by omega) (ej.trans eu.symm)
  · exact Nat.find_min ex uv ⟨lt_of_le_of_ne pu eu,up,j,jp,by omega,ej⟩

end PrimeGap378233
#print axioms PrimeGap378233.neighboring_defect
#print axioms PrimeGap378233.prime_terms_unbounded

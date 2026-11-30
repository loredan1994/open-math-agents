import EventualPrimeOrder
import Split
namespace PrimeGap378233
open OMA.S_oeis_a378233

/-- Completeness of the prime terms in a finite initial segment: whenever
a prime is seen, each smaller prime was seen at an earlier positive index. -/
def PrimePrefix (I : ℕ) : Prop := ∀ i, 0 < i → i ≤ I → (a i).Prime →
  ∀ p, p.Prime → p < a i → ∃ j, 0 < j ∧ j < i ∧ a j=p

theorem H3_iff_prefixes : OMA.R_oeis_a378233_R1.H3 ↔ ∀ I, PrimePrefix I := by
  constructor
  · intro H I i ip _ hp p pp small
    have big : 3 ≤ i := by
      by_contra! no
      have v : a i ≤ 2 := by
        rcases (show i=1 ∨ i=2 by omega) with rfl|rfl <;> simp
      have := pp.two_le
      omega
    obtain ⟨k,rfl⟩ : ∃ k, i=k+3 := ⟨i-3,by omega⟩
    have S := output_spec k
    have eq := (Nat.prime_dvd_prime_iff_eq S.1 hp).mp S.2.1.2.2
    have absent : pick k ∉ terms k := eq ▸ S.2.1.2.1
    obtain ⟨j,jp,jk,ej⟩ := history_index (H k absent p pp (show p < pick k by rwa [eq]))
    exact ⟨j,jp,by omega,ej⟩
  · intro H k missing p pp small
    change pick k ∉ terms k at missing
    change p < pick k at small
    obtain ⟨j,jp,b,eq⟩ := picked_prime_occurs k
    have last : j=k+3 := by
      by_contra! ne
      exact missing (eq ▸ in_history jp (by omega : j ≤ k+2))
    subst j
    obtain ⟨l,pos,early,el⟩ := H (k+3) (k+3) (by omega) le_rfl (eq ▸ (output_spec k).1)
      p pp (eq ▸ small)
    exact el ▸ in_history pos (by omega : l ≤ k+2)

/-- Checking through any occurrence of a prime beyond the onset of
eventual order decides H3 without first assuming all small primes occur. -/
theorem H3_iff_prefix_of_milestone {B S I : ℕ} (sb : B ≤ S) (sp : S.Prime)
    (seen : ∃ i, 0 < i ∧ i ≤ I ∧ a i=S)
    (tail : ∀ p ≥ B, p.Prime →
      ∃ i, 0 < i ∧ a i=p ∧ ∀ j, 0 < j → (a j).Prime → p < a j → i < j) :
    OMA.R_oeis_a378233_R1.H3 ↔ PrimePrefix I := by
  refine ⟨fun h => H3_iff_prefixes.mp h I,fun h => H3_iff_prefixes.mpr ?_⟩
  intro J j jp _ pr p pp pq
  by_cases early : j ≤ I
  · exact h j jp early pr p pp pq
  by_cases big : B ≤ p
  · obtain ⟨l,lp,eq,b⟩ := tail p big pp
    exact ⟨l,lp,b j jp pr pq,eq⟩
  obtain ⟨i,ip,idx,si⟩ := seen
  obtain ⟨l,lp,li,el⟩ := h i ip idx (si ▸ sp) p pp (by rw [si]; omega)
  exact ⟨l,lp,by omega,el⟩

end PrimeGap378233
#print axioms PrimeGap378233.H3_iff_prefix_of_milestone

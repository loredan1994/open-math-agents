import FactorBirth
import Mathlib.NumberTheory.Bertrand

namespace PrimeGap378233
open OMA.S_oeis_a378233
open scoped Classical

/-- If every selector is bounded by B, each output up to and including the
first multiple of p is at most B*p: the candidate pick(k)*p was unused. -/
private theorem cap_before_factor {p B i : ℕ} (hp : p.Prime) (hi : 0 < i)
    (upper : ∀ k, pick k ≤ B) (fresh : ∀ j, 0 < j → j < i → ¬p ∣ a j) : a i ≤ B*p := by
  by_cases early : i ≤ 2
  · have base := (output_spec 0).1.two_le.trans (upper 0)
    have t := hp.two_le
    have small : a i ≤ 2 := by interval_cases i <;> simp_all
    nlinarith
  obtain ⟨k,rfl⟩ : ∃ k, i=k+3 := ⟨i-3,by omega⟩
  obtain ⟨prime,spec⟩ := output_spec k
  have absent : pick k*p ∉ terms k := by
    intro mem
    obtain ⟨j,hj,b,eq⟩ := history_index mem
    exact fresh j hj (by omega) (eq ▸ dvd_mul_left p _)
  exact (spec.2 (show pick k*p ∈ _ from ⟨Nat.mul_pos prime.pos hp.pos,absent,dvd_mul_right ..⟩)).trans
    (Nat.mul_le_mul_right p (upper k))

/-- The product of the first carrier of P and the preceding term must
contain every prime between a putative selector bound B and P. Three
suitable primes exceed the available product bound. -/
theorem unbounded_pick (B : ℕ) : ∃ k, B < pick k := by
  by_contra! upper
  have Btwo := (output_spec 0).1.two_le.trans (upper 0)
  obtain ⟨u,ub,hu⟩ := Nat.exists_infinite_primes (2*B*B+1)
  obtain ⟨v,vb,hv⟩ := Nat.exists_infinite_primes (u+1)
  obtain ⟨P,hP,vP,Pcap⟩ := Nat.exists_prime_lt_and_le_two_mul v hv.ne_zero
  obtain ⟨i,hi,_,di⟩ := factor_by_square hP
  have ex : ∃ j, 0 < j ∧ P ∣ a j := ⟨i,hi,di⟩
  let j := Nat.find ex
  obtain ⟨positive,div⟩ := Nat.find_spec ex
  change 0 < j at positive
  change P ∣ a j at div
  have fresh : ∀ m, 0 < m → m < j → ¬P ∣ a m :=
    fun m hm lt d => Nat.find_min ex lt ⟨hm,d⟩
  have j2 : 2 ≤ j := by
    by_contra! sm
    have e : j=1 := by omega
    exact hP.not_dvd_one (by simpa [e] using div)
  obtain ⟨k,eq⟩ : ∃ k, j=k+2 := ⟨j-2,by omega⟩
  let x := a (k+1)*a (k+2)
  have xp : 0<x := Nat.mul_pos (all_pos _ (by omega)) (all_pos _ (by omega))
  have Px : P ∣ x := dvd_mul_of_dvd_right (eq ▸ div) _
  have bounds {l} (lpos : 0 < l) (le : l ≤ j) : a l ≤ B*P :=
    cap_before_factor hP lpos upper (fun m hm mb => fresh m hm (by omega))
  have xbound : x ≤ (B*P)*(B*P) := Nat.mul_le_mul
    (bounds (l:=k+1) (by omega) (by omega)) (bounds (l:=k+2) (by omega) (by omega))
  have forced {s} (hs : s.Prime) (small : s < P) (large : B < s) : s ∣ x := by
    by_contra miss
    have lb : s ≤ pick k := missing_le_thePrime xp hs hP small Px miss
    exact (not_le_of_gt large) (lb.trans (upper k))
  have bu : B < u := by nlinarith
  have uv : u < v := by omega
  have ux := forced hu (by omega) bu
  have vx := forced hv vP (by omega)
  have cop : u.Coprime v := (Nat.coprime_primes hu hv).mpr uv.ne
  have cup : u.Coprime P := (Nat.coprime_primes hu hP).mpr (by omega)
  have cvp : v.Coprime P := (Nat.coprime_primes hv hP).mpr vP.ne
  have all : u*v*P ∣ x := (cup.mul_left cvp).mul_dvd_of_dvd_of_dvd (cop.mul_dvd_of_dvd_of_dvd ux vx) Px
  have large : B*B*P < u*v := calc
    B*B*P ≤ B*B*(2*v) := Nat.mul_le_mul_left _ Pcap
    _ = (2*B*B)*v := by ring
    _ < u*v := Nat.mul_lt_mul_of_pos_right (by omega) hv.pos
  have big := Nat.mul_lt_mul_of_pos_right large hP.pos
  have small := (Nat.le_of_dvd xp all).trans xbound
  have tidy : B*B*P*P = B*P*(B*P) := by ring
  omega

theorem unbounded_pick_tail (B N : ℕ) : ∃ k ≥ N, B < pick k := by
  obtain ⟨k,large⟩ := unbounded_pick (max B ((Finset.range N).sup pick))
  refine ⟨k,?_,by omega⟩
  by_contra! low
  have := Finset.le_sup (f:=pick) (Finset.mem_range.mpr low)
  omega

end PrimeGap378233
#print axioms PrimeGap378233.unbounded_pick_tail

import BirthForm
import Mathlib.NumberTheory.Primorial

namespace PrimeGap378233
open OMA.S_oeis_a378233

noncomputable def pickedIndices (k d : ℕ) : Finset ℕ := (Finset.range k).filter fun i => pick i=d
noncomputable def pickCount (k d : ℕ) : ℕ := (pickedIndices k d).card
def frontierPrimes (d q : ℕ) : Finset ℕ := (Nat.primesLE q).filter fun u => d<u ∧ u<q
noncomputable def carrierIndices (k t : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (k+2)).filter fun j => t ∣ a j

private theorem carrier_bound {q d k L t : ℕ} (hq : q.Prime) (ht : t.Prime)
    (dt : d ≤ t) (wide : q ≤ L*d) (fresh : ∀ j, 0<j → j≤k+2 → ¬q ∣ a j) :
    (carrierIndices k t).card ≤ pickCount k t + (L*Nat.primeCounting q+2) := by
  classical
  let P := pickedIndices k t
  let M := (Nat.primesLE q) ×ˢ (Finset.Icc 1 L)
  let A := P.image fun i => a (i+3)
  let B := M.image fun z => z.1*(t*z.2)
  have cover : (carrierIndices k t).image a ⊆ A ∪ B ∪ {1,2} := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨ji,div⟩ := Finset.mem_filter.mp hj
    obtain ⟨jp,ju⟩ := Finset.mem_Icc.mp ji
    by_cases seed : j≤2
    · exact Finset.mem_union_right _ (by interval_cases j <;> simp_all)
    apply Finset.mem_union_left
    obtain ⟨i,rfl⟩ : ∃ i, j=i+3 := ⟨j-3,by omega⟩
    let s := pick i
    have S := output_spec i
    by_cases same : s=t
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),same⟩,rfl⟩)
    apply Finset.mem_union_right
    obtain ⟨m,eq⟩ := S.2.1.2.2
    change a (i+3)=s*m at eq
    have tm : t ∣ m := (ht.dvd_mul.mp (eq ▸ div : t ∣ s*m)).resolve_left
      (fun ts => same ((Nat.prime_dvd_prime_iff_eq ht S.1).mp ts).symm)
    obtain ⟨z,ez⟩ := tm
    have pos := all_pos (i+3) (by omega)
    have mp := Nat.pos_of_mul_pos_left (lt_of_lt_of_eq pos eq)
    have zp := Nat.pos_of_mul_pos_left (lt_of_lt_of_eq mp ez)
    have cap := before_value (k:=i) hq (fun j hj hb => fresh j hj (by omega))
    change a (i+3) ≤ s*q at cap
    rw [eq] at cap
    have ml := Nat.le_of_mul_le_mul_left cap S.1.pos
    have wl := wide.trans (Nat.mul_le_mul_left L dt)
    have zl := Nat.le_of_mul_le_mul_left (show t*z ≤ t*L by rw [← ez,Nat.mul_comm t L]; omega) ht.pos
    have sb := (before_birth hq (by omega : 0 < i+3)
      (fun j hj hb => fresh j hj (by omega))).2 s S.1 S.2.1.2.2
    exact Finset.mem_image.mpr ⟨(s,z),Finset.mem_product.mpr
      ⟨Nat.mem_primesLE.mpr ⟨sb,S.1⟩,Finset.mem_Icc.mpr ⟨zp,zl⟩⟩,(eq.trans (by rw [ez])).symm⟩
  have inj : Set.InjOn a (carrierIndices k t : Set ℕ) := by
    intro i hi j hj eq
    have pi := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
    have pj := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
    rcases lt_trichotomy i j with lt|e|gt
    · exact False.elim (earlier_ne pi lt eq)
    · exact e
    · exact False.elim (earlier_ne pj gt eq.symm)
  have c := Finset.card_le_card cover
  rw [Finset.card_image_of_injOn inj] at c
  have c1 := Finset.card_union_le A B
  have c2 := Finset.card_union_le (A∪B) ({1,2}:Finset ℕ)
  have ca : A.card ≤ pickCount k t := Finset.card_image_le
  have cb : B.card ≤ L*Nat.primeCounting q := by
    apply Finset.card_image_le.trans
    simp [M,Nat.mul_comm]
  have cp : ({1,2}:Finset ℕ).card = 2 := by decide
  omega

private theorem witness {q d k i : ℕ} (hq : q.Prime) (mass : q^4 < primorial (d-1))
    (fresh : ∀ j, 0<j → j≤k+2 → ¬q ∣ a j) (ik : i<k) (large : d ≤ pick i) :
    ∃ u ∈ frontierPrimes d q, pick i < u ∧ (u ∣ a (i+1) ∨ u ∣ a (i+2)) := by
  let x := a (i+1)*a (i+2)
  have xp : 0 < x := Nat.mul_pos (all_pos _ (by omega)) (all_pos _ (by omega))
  have pre (j : ℕ) (hj : 0<j) (hb : j≤k+2) := before_birth hq hj (fun l hl hlj => fresh l hl (by omega))
  have cap : x ≤ q^4 := by
    have b := Nat.mul_le_mul (pre (i+1) (by omega) (by omega)).1 (pre (i+2) (by omega) (by omega)).1
    dsimp [x]; convert b using 1; ring
  by_cases kern : PrimorialKernel x
  · exfalso
    have dvd : primorial (d-1) ∣ x := by
      rw [primorial_eq_prod_primesLE]
      apply Finset.prod_primes_dvd
      · intro s hs; exact (Nat.prime_of_mem_primesLE hs).prime
      · intro s hs
        obtain ⟨b,sp⟩ := Nat.mem_primesLE.mp hs
        by_contra miss
        have le := (kernel_isLeast xp kern).2 (show s ∈ _ from ⟨sp,miss⟩)
        change pick i ≤ s at le
        have := sp.two_le
        omega
    exact (not_lt_of_ge ((Nat.le_of_dvd xp dvd).trans cap)) mass
  have high := (gap_isGreatest xp kern).1.2.1
  change pick i < x.primeFactors.sup id at high
  by_contra! none
  have ub : x.primeFactors.sup id ≤ pick i := by
    apply Finset.sup_le
    intro u hu
    change u ≤ pick i
    by_contra! largeu
    have pu := Nat.prime_of_mem_primeFactors hu
    have div := pu.dvd_mul.mp (show u ∣ a (i+1)*a (i+2) from Nat.dvd_of_mem_primeFactors hu)
    have uq : u<q := by
      rcases div with e|e
      · have le := (pre (i+1) (by omega) (by omega)).2 u pu e
        exact lt_of_le_of_ne le (fun eq => fresh _ (by omega) (by omega) (eq ▸ e))
      · have le := (pre (i+2) (by omega) (by omega)).2 u pu e
        exact lt_of_le_of_ne le (fun eq => fresh _ (by omega) (by omega) (eq ▸ e))
    have mem : u ∈ frontierPrimes d q := Finset.mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨uq.le,pu⟩,by omega,uq⟩
    exact div.elim (none u mem largeu).1 (none u mem largeu).2
  omega

private theorem charge {k t : ℕ} (S : Finset ℕ)
    (link : ∀ i, i<k → pick i=t → ∃ u ∈ S, u ∣ a (i+1) ∨ u ∣ a (i+2)) :
    pickCount k t ≤ 2*∑ u ∈ S, (carrierIndices k u).card := by
  classical
  let A (u : ℕ) := (carrierIndices k u).image (fun j => j-1)
  let B (u : ℕ) := (carrierIndices k u).image (fun j => j-2)
  have sub : pickedIndices k t ⊆ S.biUnion (fun u => A u ∪ B u) := by
    intro i hi
    obtain ⟨inrange,sel⟩ := Finset.mem_filter.mp hi
    have ik := Finset.mem_range.mp inrange
    obtain ⟨u,hu,div⟩ := link i ik sel
    apply Finset.mem_biUnion.mpr
    refine ⟨u,hu,?_⟩
    rcases div with e|e
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i+1,Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,e⟩,by omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i+2,Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,e⟩,by omega⟩)
  calc
    pickCount k t ≤ _ := Finset.card_le_card sub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ u ∈ S, 2*(carrierIndices k u).card := by
      apply Finset.sum_le_sum
      intro u _
      have a : (A u).card ≤ (carrierIndices k u).card := Finset.card_image_le
      have b : (B u).card ≤ (carrierIndices k u).card := Finset.card_image_le
      have c := Finset.card_union_le (A u) (B u)
      omega
    _ = _ := (Finset.mul_sum ..).symm

theorem frontier_pick_count {q d k L : ℕ} (hq : q.Prime) (_dp : d.Prime)
    (wide : q ≤ L*d) (mass : q^4 < primorial (d-1))
    (fresh : ∀ j, 0<j → j≤k+2 → ¬q ∣ a j) :
    pickCount k d ≤ 3^(frontierPrimes d q).card * (L*Nat.primeCounting q+2) := by
  classical
  let W := frontierPrimes d q
  let E := L*Nat.primeCounting q+2
  have sumBound (S : Finset ℕ) (sub : S ⊆ W)
      (closed : ∀ u ∈ S, ∀ v ∈ W, u<v → v ∈ S) :
      2*(∑ u ∈ S, (carrierIndices k u).card) + E ≤ 3^S.card * E := by
    induction S using Finset.induction_on_min with
    | empty => simp
    | insert u S below ih =>
      have uW := sub (Finset.mem_insert_self u S)
      have ne : u ∉ S := fun bad => (Nat.lt_irrefl _) (below u bad)
      have Su : S ⊆ W := fun z hz => sub (Finset.mem_insert_of_mem hz)
      have erase {v : ℕ} (uv : u<v) (mem : v ∈ insert u S) : v ∈ S :=
        (Finset.mem_insert.mp mem).resolve_left uv.ne'
      have Sclosed : ∀ z ∈ S, ∀ v ∈ W, z<v → v ∈ S := by
        intro z hz v hv zv
        exact erase ((below z hz).trans zv) (closed z (Finset.mem_insert_of_mem hz) v hv zv)
      have prev := ih Su Sclosed
      have sm : u ∈ frontierPrimes d q := uW
      obtain ⟨pm,du,_⟩ := Finset.mem_filter.mp sm
      have up := Nat.prime_of_mem_primesLE pm
      have cb := carrier_bound hq up du.le wide fresh
      have ct : pickCount k u ≤ 2*∑ z ∈ S, (carrierIndices k z).card := by
        apply charge S
        intro i hi eq
        obtain ⟨v,vw,uv,hit⟩ := witness hq mass fresh hi (show d ≤ pick i by omega)
        rw [eq] at uv
        exact ⟨v,erase uv (closed u (Finset.mem_insert_self u S) v vw uv),hit⟩
      rw [Finset.sum_insert ne,Finset.card_insert_of_notMem ne,pow_succ]
      change (carrierIndices k u).card ≤ pickCount k u + E at cb
      nlinarith
  have all := sumBound W (fun _ h => h) (fun _ _ _ h _ => h)
  have pay : pickCount k d ≤ 2*∑ z ∈ W, (carrierIndices k z).card := by
    apply charge W
    intro i hi eq
    obtain ⟨v,vw,_,hit⟩ := witness hq mass fresh hi eq.ge
    exact ⟨v,vw,hit⟩
  change pickCount k d ≤ 3^W.card * E
  omega

end PrimeGap378233
#print axioms PrimeGap378233.frontier_pick_count

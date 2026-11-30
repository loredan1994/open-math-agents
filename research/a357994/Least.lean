import OMAStatements.S_oeis_a357994
namespace Sycamore357994
open OMA.S_oeis_a357994

/-- Finite search realizes the least unused positive multiple. -/
theorem first_spec {p : ℕ} (hp : 0 < p) (l : List ℕ) :
    ∃ k : ℕ, 0 < k ∧ firstNew p l = p*k ∧ p*k ∉ l ∧
      ∀ j : ℕ, 0 < j → j < k → p*j ∈ l := by
  let f := fun k : ℕ => p*(k+1)
  have inj : Function.Injective f := by
    intro i j h
    have e : i+1=j+1 := Nat.eq_of_mul_eq_mul_left hp h
    omega
  have exists_missing : ∃ i < l.length+1, f i ∉ l := by
    by_contra! h
    have sub : (Finset.range (l.length+1)).image f ⊆ l.toFinset := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact List.mem_toFinset.mpr (h i (Finset.mem_range.mp hi))
    have bound := (Finset.card_le_card sub).trans (List.toFinset_card_le l)
    rw [Finset.card_image_of_injective _ inj,Finset.card_range] at bound
    omega
  obtain ⟨i,hi,hm⟩ := exists_missing
  let xs := (List.range (l.length+1)).map f
  have mem : f i ∈ xs := List.mem_map_of_mem (List.mem_range.mpr hi)
  have hh : (xs.find? (fun m => decide (m ∉ l))).isSome := List.find?_isSome.mpr ⟨_,mem,by simp [hm]⟩
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hh
  obtain ⟨missing,k,hk,ek,prev⟩ := List.find?_eq_some_iff_getElem.mp hv
  have ev : f k = v := by simpa [xs] using ek
  refine ⟨k+1,by omega,?_,?_,?_⟩
  · change (xs.find? _).getD 0 = f k
    rw [hv]; exact ev.symm
  · simpa [← ev,f] using missing
  · intro j hj hjk
    have h := prev (j-1) (by omega)
    simpa [xs,f,Nat.sub_add_cancel hj] using h

private theorem max_origin (l : List ℕ) (h : l ≠ []) :
    l.foldr max 0 ∈ l := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    by_cases ht : t = []
    · simp [ht]
    · have mem := ih ht
      simp only [List.foldr_cons,List.mem_cons]
      by_cases le : t.foldr max 0 ≤ a
      · exact Or.inl (max_eq_left le)
      · rw [max_eq_right (by omega : a ≤ t.foldr max 0)]
        exact Or.inr mem

theorem selector {x y : ℕ} (hx : 1 < x) (l : List ℕ) :
    ∃ r : ℕ, 1 < r ∧ r ∣ x ∧ nxt (x::y::l) = firstNew r (x::y::l) := by
  let c := (List.range (x+1)).filter (fun p => decide (p.Prime ∧ p ∣ x ∧ ¬ p ∣ y))
  by_cases hc : c = []
  · let r := x.primeFactors.prod id
    have hxr : r ∣ x := Nat.prod_primeFactors_dvd x
    have positive : 0 < r := Nat.pos_of_dvd_of_pos hxr (by omega)
    have he : x.minFac ∈ x.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,by omega⟩
    have div : x.minFac ∣ r := Finset.dvd_prod_of_mem id he
    have lb := (Nat.minFac_prime (by omega : x ≠ 1)).two_le.trans (Nat.le_of_dvd positive div)
    refine ⟨_,lb,hxr,?_⟩
    change (if c.isEmpty then _ else _) = _
    simp [hc,r]
  · let vs := c.map (fun p => firstNew p (x::y::l))
    have hv : vs ≠ [] := by simpa [vs] using hc
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp (max_origin vs hv)
    have pred := List.mem_filter.mp hr
    have props : r.Prime ∧ r ∣ x ∧ ¬ r ∣ y := of_decide_eq_true pred.2
    refine ⟨r,props.1.one_lt,props.2.1,?_⟩
    change (if c.isEmpty then _ else vs.foldr max 0) = _
    simpa [List.isEmpty_iff,hc] using eq.symm
end Sycamore357994
#print axioms Sycamore357994.first_spec
#print axioms Sycamore357994.selector

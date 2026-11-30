import Registered
import PinsRecords

namespace Vincular.Pins
open Finset OMA.S_mo_290487

abbrev rightSlice {n : ℕ} (k : Option ℕ) (a r : ℕ) (J : Finset (Fin (n+1))) :=
  (slice (@Rstat n) k a r).filter fun π => J ⊆ rightMarks π

theorem marked_subset_iff {n : ℕ} (J : Finset (Fin (n+1))) (π : PermN n) :
    J ⊆ rightMarks π ↔ ∀ j∈J, entry (word π) j.val = j.val+2 := by
  simp only [rightMarks,Finset.subset_iff,mem_filter,mem_univ,true_and]

theorem none_mem {n a r : ℕ} (J : Finset (Fin (n+1))) (π : PermN n) :
    π ∈ rightSlice none a r J ↔ 0<a ∧ a≤n+2 ∧ (word π).idxOf 1=n+2-a ∧
      rightRecords (fun x y => x<y) (word π)=r ∧ J⊆rightMarks π := by
  have oi := idxOf_word π (0 : Fin (n+2))
  change (word π).idxOf 1=(π.symm 0).val at oi
  have bound := (π.symm 0).isLt
  simp only [rightSlice,slice,mem_filter,mem_univ,true_and, true_or, Rstat,plainRight]
  have len : (word π).length=n+2 := by simp
  rw [len]
  constructor
  · rintro ⟨⟨eq,record⟩,marks⟩
    exact ⟨by omega,by omega,by omega,record,marks⟩
  · rintro ⟨ha,hb,eq,record,marks⟩
    exact ⟨⟨by omega,record⟩,marks⟩

theorem some_mem {n k a r : ℕ} (hk : 0<k) (J : Finset (Fin (n+1))) (π : PermN n) :
    π ∈ rightSlice (some k) a r J ↔ a<n+2-k ∧ 0<a ∧ (word π).idxOf 1=n+2-a ∧
      (word π).idxOf 2=n+2-k-a-1 ∧ rightRecords (fun x y => x<y) (word π)=r ∧ J⊆rightMarks π := by
  simp only [rightSlice,slice,mem_filter,mem_univ,true_and, Option.some_ne_none, false_or,
    Option.some.injEq,Rstat,plainRight]
  have len : (word π).length=n+2 := by simp
  rw [len]
  have test := positive_right_iff (a:=a) π hk
  tauto

private theorem count_restriction {n : ℕ} (G : Graph (Fin n)) (h : Compatible G)
    (Q : Finset (Equiv.Perm (Fin n))) (d r : ℕ)
    (ident : ∀π, π∈Q ↔ Matches G π ∧ rightRecords (fun x y=>x<y) (word π)=r)
    (calcRecord : ∀π, rightRecords (fun x y=>x<y) (word π.val) =
      1 + (rightRecSet (compress G h π) d).card) :
    Q.card = Fintype.card {τ : Equiv.Perm (Fin (n-(slots G).card)) // 1+(rightRecSet τ d).card=r} := by
  classical
  let e := compress G h
  let equiv : ↥Q ≃ {τ : Equiv.Perm (Fin (n-(slots G).card)) // 1+(rightRecSet τ d).card=r} := {
    toFun := fun π => ⟨e ⟨π.val,((ident _).mp π.property).1⟩,by
      have valueEq := ((ident _).mp π.property).2
      exact (calcRecord ⟨π.val,((ident _).mp π.property).1⟩).symm.trans valueEq⟩
    invFun := fun τ => ⟨(e.symm τ.val).val, (ident _).mpr ⟨(e.symm τ.val).property,by
      rw [calcRecord (e.symm τ.val)]
      change 1 + (rightRecSet (e (e.symm τ.val)) d).card = r
      simpa using τ.property⟩⟩
    left_inv := by
      intro π
      apply Subtype.ext
      change (e.symm (e ⟨π.val,((ident _).mp π.property).1⟩)).val = π.val
      rw [Equiv.symm_apply_apply]
    right_inv := by intro τ;apply Subtype.ext;exact e.apply_symm_apply _ }
  simpa using Fintype.card_congr equiv

theorem right_none {n a r : ℕ} (J : Finset (Fin (n+1))) (p : Fin (n+2))
    (ha : 0<a) (bound : a≤n+2) (hp : p.val=n+2-a) (h : Compatible (onePins J p)) :
    (rightSlice none a r J).card = Fintype.card {τ : Equiv.Perm (Fin (n+2-(slots (onePins J p)).card)) //
      1+(rightRecSet τ (n+1-p.val-(J.filter fun j => p.val<j.val).card)).card = r} := by
  apply count_restriction _ h _ _ _ _ (one_records J p h)
  intro π
  rw [none_mem,one_matches_iff,marked_subset_iff,hp]
  tauto

theorem right_some {n a r k : ℕ} (hk : 0<k) (J : Finset (Fin (n+1))) (p q : Fin (n+2))
    (ha : 0<a) (bound : a<n+2-k) (hp : p.val=n+2-a) (hq : q.val=n+2-k-a-1)
    (h : Compatible (twoPins J p q)) :
    (rightSlice (some k) a r J).card = Fintype.card {τ : Equiv.Perm (Fin (n+2-(slots (twoPins J p q)).card)) //
      1+(rightRecSet τ (n+1-p.val-(J.filter fun j => p.val<j.val).card)).card = r} := by
  have qp : q < p := by change q.val<p.val;omega
  apply count_restriction _ h _ _ _ _ (two_records J qp h)
  intro π
  rw [some_mem hk,two_matches_iff,marked_subset_iff,hq,hp]
  tauto

private theorem zero_of_empty {α : Type*} {S : Finset α} (h : ∀ x, x∉S) : S.card=0 :=
  Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr h)

theorem none_outside {n a r : ℕ} (J : Finset (Fin (n+1))) (bad : ¬ (0<a ∧ a≤n+2)) :
    (rightSlice none a r J).card = 0 := zero_of_empty fun π h => by
  obtain ⟨lo,hi,_⟩ := (none_mem J π).mp h
  exact bad ⟨lo,hi⟩

theorem some_outside {n a r k : ℕ} (hk : 0<k) (J : Finset (Fin (n+1))) (bad : ¬ (0<a ∧ a<n+2-k)) :
    (rightSlice (some k) a r J).card = 0 := zero_of_empty fun π h => by
  obtain ⟨hi,lo,_⟩ := (some_mem hk J π).mp h
  exact bad ⟨lo,hi⟩

theorem none_forbidden {n a r : ℕ} (J : Finset (Fin (n+1))) (p : Fin (n+2))
    (hp : p.val=n+2-a) (bad : ¬ ∀ j∈J, j.castSucc≠p) : (rightSlice none a r J).card = 0 :=
  zero_of_empty fun π mem => by
    obtain ⟨_,_,pos,_,marks⟩ := (none_mem J π).mp mem
    apply bad ((one_possible J p).mp ⟨π,(one_matches_iff J p π).mpr ?_⟩)
    exact ⟨pos.trans hp.symm,(marked_subset_iff J π).mp marks⟩

theorem some_forbidden {n a r k : ℕ} (hk : 0<k) (J : Finset (Fin (n+1))) (p q : Fin (n+2))
    (hp : p.val=n+2-a) (hq : q.val=n+2-k-a-1)
    (bad : ¬ (q≠p ∧ (∀ j∈J, j.castSucc≠p) ∧ (∀ j∈J, j.castSucc=q ↔ j=0))) :
    (rightSlice (some k) a r J).card = 0 := zero_of_empty fun π mem => by
  obtain ⟨_,_,one,two,_,marks⟩ := (some_mem hk J π).mp mem
  apply bad ((two_possible J p q).mp ⟨π,(two_matches_iff J p q π).mpr ?_⟩)
  exact ⟨two.trans hq.symm,one.trans hp.symm,(marked_subset_iff J π).mp marks⟩

#print axioms right_none
#print axioms right_some
end Vincular.Pins

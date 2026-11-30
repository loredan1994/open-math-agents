import RunsFree

namespace Vincular.Runs
open OMA.S_mo_290487

def freeAlphabet (u p : Word) := u.toFinset \ p.toFinset
def surviving {N : ℕ} (E : Finset (Fin N)) : Word := contract (edges E) (alphabet N)

theorem contract_nodup {w : Word} (E : List ℕ) (hn : w.Nodup) : (contract E w).Nodup := by
  induction E generalizing w with
  | nil => exact hn
  | cons x es ih => exact ih (hn.filter _)

theorem splitAlphabet {u p : Word} (hn : u.Nodup) (pn : p.Nodup) (sub : ∀ x∈p, x∈u) :
    (p++(freeAlphabet u p).sort).Perm u := by
  have h : (p++(freeAlphabet u p).sort).Nodup := List.nodup_append.mpr ⟨pn,Finset.sort_nodup _ _,by
    intro a ha b hb eq
    have hn := (Finset.mem_sdiff.mp ((Finset.mem_sort _).mp hb)).2
    exact hn (List.mem_toFinset.mpr (eq ▸ ha))⟩
  apply (List.perm_ext_iff_of_nodup h hn).mpr
  intro x
  simp [freeAlphabet]
  grind

theorem free_size {u p : Word} (hn : u.Nodup) (pn : p.Nodup) (sub : ∀ x∈p, x∈u) :
    (freeAlphabet u p).card=u.length-p.length := by
  have h := (splitAlphabet hn pn sub).length_eq
  simp at h; omega

theorem drop_prefix {p w : Word} (h : p <+: w) : p++w.drop p.length = w := by
  obtain ⟨t,rfl⟩ := h
  simp

/-- Remove a fixed prefix from a permutation of an arbitrary alphabet. -/
def prefixEquiv (u p : Word) (hn : u.Nodup) (pn : p.Nodup) (sub : ∀ x∈p, x∈u) :
    {w : {w : Word // w.Perm u} // p <+: w.val} ≃ {v : Word // v.Perm (freeAlphabet u p).sort} where
  toFun w := ⟨w.val.val.drop p.length,by
    apply (List.perm_append_left_iff p).mp
    rw [drop_prefix w.property]
    exact w.val.property.trans (splitAlphabet hn pn sub).symm⟩
  invFun v := ⟨⟨p++v.val,(v.property.append_left p).trans (splitAlphabet hn pn sub)⟩,⟨v.val,rfl⟩⟩
  left_inv w := Subtype.ext (Subtype.ext (drop_prefix w.property))
  right_inv _ := Subtype.ext List.drop_left

/-- The source condition can be either a prescribed first letter, or a
prescribed first two letters, already converted to the surviving prefix by
canonical_starts / canonical_two. -/
noncomputable def markedFreeEquiv {N : ℕ} (E : Finset (Fin N)) (p : Word)
    (pn : p.Nodup) (sub : ∀ x∈p,x∈surviving E) :
    {w : MarkedWord E // p <+: (canonicalEquiv E w).val} ≃
      Equiv.Perm (Fin (freeAlphabet (surviving E) p).card) :=
  (canonicalEquiv E).subtypeEquivOfSubtype |>.trans <|
    (prefixEquiv _ p (contract_nodup _ (List.nodup_range' 1)) pn sub).trans
      (freeWordEquiv _).symm

theorem suffix_decode {N : ℕ} (E : Finset (Fin N)) (p : Word)
    (pn : p.Nodup) (sub : ∀ x∈p,x∈surviving E) (w) :
    p++freeWord _ (markedFreeEquiv E p pn sub w)=(canonicalEquiv E w.val).val := by
  let A := freeAlphabet (surviving E) p
  let tail := (prefixEquiv _ p (contract_nodup _ (List.nodup_range' 1)) pn sub)
    ((canonicalEquiv E).subtypeEquivOfSubtype (p:=fun v => p <+: v.val) w)
  have h := congrArg Subtype.val ((freeWordEquiv A).apply_symm_apply tail)
  change freeWord A (markedFreeEquiv E p pn sub w) =
    ((canonicalEquiv E w.val).val).drop p.length at h
  rw [h]
  exact drop_prefix w.property

theorem free_rank {u p : Word} (hn : u.Nodup) (a : ℕ) (lo : ∀ x∈p,a≤x) :
    ((freeAlphabet u p).filter (·<a)).card=(u.filter (·<a)).length := by
  have h : (freeAlphabet u p).filter (·<a)= (u.filter (·<a)).toFinset := by
    ext x
    simp [freeAlphabet]
    grind
  rw [h,List.toFinset_card_of_nodup (hn.filter _)]

/-- Whole left-record statistic for both one- and two-prescribed-head cases.
The free permutation is the result of the explicit bijection above. -/
theorem free_record_weight {N : ℕ} (E : Finset (Fin N)) (a : ℕ) (s : Word)
    (pn : (a::s).Nodup) (sub : ∀ x∈a::s,x∈surviving E) (lo : ∀ x∈s,a≤x) (w) :
    ((positions w.val.val).filter (leftMin w.val.val)).length =
      1+(leftRecSet (markedFreeEquiv E (a::s) pn sub w)
        (((freeAlphabet (surviving E) (a::s)).filter (·<a)).card)).card := by
  have h := suffix_decode E (a::s) pn sub w
  let A := freeAlphabet (surviving E) (a::s)
  let π := markedFreeEquiv E (a::s) pn sub w
  change a::(s++freeWord A π)=(canonicalEquiv E w.val).val at h
  rw [left_record_weight h.symm,below_filter a a _ le_rfl,below_skip s _ lo,
    below_freeWord]

theorem canonical_free_size {N : ℕ} (E : Finset (Fin N)) (p : Word)
    (pn : p.Nodup) (sub : ∀ x∈p,x∈surviving E) :
    (freeAlphabet (surviving E) p).card=N+1-E.card-p.length := by
  rw [free_size (u:=surviving E) (contract_nodup _ (List.nodup_range' 1)) pn sub]
  rw [surviving,canonical_size]

end Vincular.Runs

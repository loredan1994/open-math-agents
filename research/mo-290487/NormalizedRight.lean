import Numeric
import PinsFiber
namespace Vincular
open Pins
theorem count_right_none {n a r} (E : Finset (Fin (n+1))) (ha : 0<a) (hb : a≤n+2)
    (free : ∀ i∈E, i.val+2≠a) :
    (rightSlice none a r (E.map (markFor n a).toEmbedding)).card = rightCount (freeSize n E 1) (cutoff a E) r := by
  let p : Fin (n+2) := ⟨n+2-a, by omega⟩
  let J := E.map (markFor n a).toEmbedding
  have f := (mapped_free_iff ha hb E p rfl).mpr free
  have h := right_none (r:=r) J p ha hb rfl (one_compatible f)
  change _ = rightCount _ _ _ at h
  rw [h]
  congr 1
  · rw [one_slots f]
    simp [J,freeSize,Nat.sub_sub]
  · exact mapped_cutoff ha hb E (fun i hi => by have := free i hi; omega)

theorem count_right_some {n a k r} (hk : 0<k) (E : Finset (Fin (n+1))) (ha : 0<a) (hb : a<n+2-k)
    (free : ∀ i∈E, i.val+2≠a) (both : ∀ i∈E, i.val+2=n+2-k ↔ i.val+1=a) :
    (rightSlice (some k) a r (E.map (markFor n a).toEmbedding)).card =
      rightCount (freeSize n E (if a ∈ Runs.edges E then 1 else 2)) (cutoff a E) r := by
  let p : Fin (n+2) := ⟨n+2-a,by omega⟩
  let q : Fin (n+2) := ⟨n+2-k-a-1,by omega⟩
  let J := E.map (markFor n a).toEmbedding
  have ne : q ≠ p := by intro e; have h := congrArg Fin.val e; dsimp [p,q] at h; omega
  have f := (mapped_free_iff ha (by omega) E p rfl).mpr free
  have ov := (mapped_overlap_iff ha hb (by omega) E q rfl).mpr both
  have h := right_some (r:=r) hk J p q ha hb rfl rfl (two_compatible ne f ov)
  change _ = rightCount _ _ _ at h
  rw [h]
  congr 1
  · rw [two_slots ne f ov]
    simp only [zero_marked_iff ha (by omega) E]
    by_cases hm : a∈Runs.edges E <;> simp [J,freeSize,hm,Nat.sub_sub]
  · exact mapped_cutoff ha (by omega) E (fun i hi => by have := free i hi; omega)

theorem no_right_none {n a r} (E : Finset (Fin (n+1))) (ha : 0<a) (hb : a≤n+2)
    (bad : ¬∀ i∈E, i.val+2≠a) :
    (rightSlice none a r (E.map (markFor n a).toEmbedding)).card=0 := by
  let p : Fin (n+2) := ⟨n+2-a,by omega⟩
  exact none_forbidden _ p rfl (fun h => bad ((mapped_free_iff ha hb E p rfl).mp h))

theorem no_right_some {n a k r} (hk : 0<k) (E : Finset (Fin (n+1))) (ha : 0<a) (hb : a<n+2-k)
    (bad : ¬((∀ i∈E, i.val+2≠a) ∧ (∀ i∈E, i.val+2=n+2-k ↔ i.val+1=a))) :
    (rightSlice (some k) a r (E.map (markFor n a).toEmbedding)).card=0 := by
  let p : Fin (n+2) := ⟨n+2-a,by omega⟩
  let q : Fin (n+2) := ⟨n+2-k-a-1,by omega⟩
  apply some_forbidden hk _ p q rfl rfl
  rintro ⟨_,hf,ho⟩
  exact bad ⟨(mapped_free_iff ha (by omega) E p rfl).mp hf, (mapped_overlap_iff ha hb (by omega) E q rfl).mp ho⟩
end Vincular

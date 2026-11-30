import Counts
import RunsPrefix
namespace Vincular

theorem mapped_free_iff {n a : ℕ} (ha : 0<a) (hb : a ≤ n+2) (E : Finset (Fin (n+1))) (p : Fin (n+2)) (hp : p.val=n+2-a) :
    (∀ j∈E.map (markFor n a).toEmbedding, j.castSucc ≠ p) ↔
      (∀ i∈E, i.val+2≠a) := by
  have h := mapped_boundary hb E
  have e : n+1-(a-1)=p.val := by omega
  rw [e] at h
  simpa only [ne_eq,Fin.ext_iff,Fin.val_castSucc] using
    h.trans (by constructor <;> (intro q i hi; have := q i hi; omega))

theorem mapped_overlap_iff {n a b : ℕ} (ha : 0<a) (hab : a<b) (hb : b≤n+2)
    (E : Finset (Fin (n+1))) (q : Fin (n+2)) (hq : q.val=b-a-1) :
    (∀ j∈E.map (markFor n a).toEmbedding, j.castSucc=q ↔ j=0) ↔
      (∀ i∈E, i.val+2=b ↔ i.val+1=a) := by
  rw [markFor_eq (by omega)]
  let f := markRelabel (n+1) (a-1) (by omega)
  have eqs (i : Fin (n+1)) : ((f i).castSucc = q ↔ i.val+2=b) ∧ (f i=0 ↔ i.val+1=a) := by
    rw [Fin.ext_iff,Fin.ext_iff]
    simp only [Fin.val_castSucc,Fin.val_zero]
    have z := mark_forbidden_first (N:=n+1) (a:=a-1) (by omega) (by omega) i
    have b' := mark_forbidden_second (N:=n+1) (a:=a-1) (b:=b-1) (by omega) (by omega) i
    change (f i).val = _ ↔ _ at z b'
    constructor <;> omega
  constructor
  · intro h i hi
    have hh := h (f i) (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
    exact (eqs i).1.symm.trans (hh.trans (eqs i).2)
  · intro h j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    exact (eqs i).1.trans ((h i hi).trans (eqs i).2.symm)

theorem zero_marked_iff {n a : ℕ} (ha : 0<a) (hb : a < n+2) (E : Finset (Fin (n+1))) :
    0 ∈ E.map (markFor n a).toEmbedding ↔ a ∈ Runs.edges E := by
  rw [markFor_eq (by omega), Finset.mem_map, Runs.mem_edges]
  constructor
  · rintro ⟨i,hi,he⟩
    have hv := congrArg Fin.val he
    have hh := (mark_forbidden_first (N:=n+1) (a:=a-1) (by omega) (by omega) i).mp hv
    exact ⟨i,hi,by omega⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨i,hi,Fin.ext ((mark_forbidden_first (N:=n+1) (a:=a-1) (by omega) (by omega) i).mpr (by omega))⟩
end Vincular

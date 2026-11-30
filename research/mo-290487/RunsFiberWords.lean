import RunsFibers
import Registered
namespace Vincular.Runs
open OMA.S_mo_290487

theorem alphabet_eq_map (N : ℕ) : alphabet N=(List.range (N+1)).map (·+1) := by
  simp [alphabet,List.range'_eq_map_range,Nat.add_comm]

noncomputable def permutationWords (n : ℕ) : PermN n ≃ {w : Word // w.Perm (alphabet (n+1))} := by
  have generated (π : PermN n) : (word π).Perm (alphabet (n+1)) := by
    rw [alphabet_eq_map]; exact word_perm π
  apply Equiv.ofBijective (fun π => ⟨word π,generated π⟩)
  constructor
  · intro π σ eq
    apply Equiv.ext
    intro i
    have h : entry (word π) i.val=entry (word σ) i.val :=
      congrArg (fun (w : {w : Word // w.Perm (alphabet (n+1))}) => entry w.val i.val) eq
    rw [entry_word,entry_word] at h
    apply Fin.ext; omega
  · intro w
    have len : w.val.length=n+2 := by simpa [alphabet] using w.property.length_eq
    have hw : StandardWord w.val := by rw [StandardWord,len]; simpa [alphabet_eq_map] using w.property
    have mem (i : Fin (n+2)) : entry w.val i.val∈w.val := by
      have hi : i.val<w.val.length := by rw [len]; exact i.isLt
      rw [get_entry hi]; exact List.getElem_mem hi
    let f (i : Fin (n+2)) : Fin (n+2) := ⟨entry w.val i.val-1,by have := (std_mem hw _).mp (mem i); omega⟩
    have ev (i : Fin (n+2)) : (f i).val+1=entry w.val i.val := by
      have := ((std_mem hw _).mp (mem i)).1; dsimp [f]; omega
    have fi : Function.Injective f := by
      intro i j he
      have eq := (ev i).symm.trans ((congrArg (fun (t : Fin (n+2)) => t.val+1) he).trans (ev j))
      apply Fin.ext
      have hi : i.val<w.val.length := by rw [len]; exact i.isLt
      have hj : j.val<w.val.length := by rw [len]; exact j.isLt
      exact (idx_entry (std_nodup hw) hi).symm.trans ((congrArg (List.idxOf · w.val) eq).trans (idx_entry (std_nodup hw) hj))
    let π := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi)
    refine ⟨π,Subtype.ext ?_⟩
    apply List.ext_getElem (by simp [word,len])
    intro i hi hj
    have lt : i<n+2 := by omega
    change (word π)[i]=_
    simp only [word,List.getElem_ofFn]
    exact (ev ⟨i,lt⟩).trans (get_entry hj)

noncomputable def markedWords {n : ℕ} (E : Finset (Fin (n+1))) :
    {π : PermN n // E ⊆ leftMarks π} ≃ MarkedWord E where
  toFun π := ⟨word π.val,(permutationWords n π.val).property,marks_subset.mp π.property⟩
  invFun w := ⟨(permutationWords n).symm ⟨w.val,w.property.1⟩,by
    have eq := congrArg Subtype.val ((permutationWords n).apply_symm_apply ⟨w.val,w.property.1⟩)
    change word _=w.val at eq
    apply marks_subset.mpr
    rw [eq]; exact w.property.2⟩
  left_inv π := Subtype.ext ((permutationWords n).symm_apply_apply π.val)
  right_inv w := by
    apply Subtype.ext
    have eq := congrArg Subtype.val ((permutationWords n).apply_symm_apply ⟨w.val,w.property.1⟩)
    exact eq

theorem start_entry {n : ℕ} (π : PermN n) (a : ℕ) : starts a (word π) ↔ entry (word π) 0=a := by
  generalize h : word π=w
  cases w with
  | nil => have := congrArg List.length h; simp [word] at this
  | cons x l => simp [entry]

theorem startsTwo_entry {n : ℕ} (π : PermN n) (a b : ℕ) : startsTwo a b (word π) ↔
    entry (word π) 0=a ∧ entry (word π) 1=b := by
  generalize h : word π=w
  cases w with
  | nil => have := congrArg List.length h; simp [word] at this
  | cons x xs =>
    cases xs with
    | nil => have := congrArg List.length h; simp [word] at this
    | cons y ys => simp [entry]

theorem surviving_mem {n : ℕ} {E : Finset (Fin (n+1))} {a : ℕ} :
    a∈surviving E ↔ 0<a ∧ a≤n+2 ∧ ∀ i∈E, i.val+2≠a := by
  rw [surviving,contract_mem]
  simp only [alphabet,List.mem_range',one_mul]
  constructor
  · rintro ⟨⟨j,h,rfl⟩,forb⟩
    refine ⟨by omega,by omega,?_⟩
    intro i hi
    exact (forb _ (mem_edges.mpr ⟨i,hi,rfl⟩)).symm
  · rintro ⟨lo,hi,forb⟩
    refine ⟨⟨a-1,by omega,by omega⟩,?_⟩
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_edges.mp he
    exact (forb i hi).symm

end Vincular.Runs

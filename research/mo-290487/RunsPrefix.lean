import RunsIntervals
namespace Vincular.Runs
open OMA.S_mo_290487

def starts (a : ℕ) (w : Word) : Prop := ∃ r, w=a::r
def startsTwo (a b : ℕ) (w : Word) : Prop := ∃ r, w=a::b::r

@[simp] theorem starts_nil (a : ℕ) : ¬starts a [] := by simp [starts]
@[simp] theorem starts_cons (a b : ℕ) (w : Word) : starts a (b::w) ↔ b=a := by simp [starts]
@[simp] theorem startsTwo_nil (a b : ℕ) : ¬startsTwo a b [] := by simp [startsTwo]
@[simp] theorem startsTwo_cons (a b x : ℕ) (w : Word) : startsTwo a b (x::w) ↔ x=a ∧ starts b w := by
  simp [startsTwo,starts]
theorem starts_mem {a : ℕ} {w : Word} (h : starts a w) : a∈w := by obtain ⟨l,rfl⟩ := h; simp
theorem startsTwo_mem {a b : ℕ} {w : Word} (h : startsTwo a b w) : a∈w ∧ b∈w := by
  obtain ⟨l,rfl⟩ := h; simp

theorem expand_cons (E : List ℕ) (x : ℕ) (w : Word) :
    expand E (x::w)=expand E [x]++expand E w := expand_append E [x] w

theorem starts_expand {E : List ℕ} (h : E.Pairwise (·>·)) (w : Word) (a : ℕ) :
    starts a (expand E w) ↔ starts a w := by
  cases w with
  | nil => simp [expand_nil]
  | cons x w =>
    obtain ⟨m,hm,_,_⟩ := maximal_interval h x
    simp [expand_cons,hm,List.range'_succ]

theorem startsTwo_expand {E : List ℕ} (h : E.Pairwise (·>·)) (w : Word) (a b : ℕ) :
    startsTwo a b (expand E w) ↔
      if a∈E then b=a+1 ∧ starts a w else startsTwo a b w := by
  cases w with
  | nil => simp [expand_nil]
  | cons x w =>
    obtain ⟨m,hm,inter,stop⟩ := maximal_interval h x
    rw [expand_cons,hm]
    cases m with
    | zero =>
      have xm : x∉E := by simpa using stop
      by_cases eq : x=a
      · subst x; simp [List.range'_succ,xm,starts_expand h]
      · simp [List.range'_succ,eq]
    | succ k =>
      have xm : x∈E := inter x (by omega) (by omega)
      by_cases eq : x=a
      · subst x; simp [List.range'_succ,xm,eq_comm]
      · simp [List.range'_succ,eq]

theorem marked_expand_val {N : ℕ} (E : Finset (Fin N)) (w) :
    expand (edges E) (canonicalEquiv E w).val=w.val := by
  have h := markedEquiv_symm (edges E) (alphabet N) (edges_desc E)
    (List.nodup_range' 1) (alphabet_marks E) (canonicalEquiv E w)
  change ((canonicalEquiv E).symm (canonicalEquiv E w)).val=_ at h
  simpa using h.symm

theorem canonical_starts {N : ℕ} (E : Finset (Fin N)) (w) (a : ℕ) :
    starts a w.val ↔ starts a (canonicalEquiv E w).val := by
  simpa only [marked_expand_val] using starts_expand (edges_desc E) (canonicalEquiv E w).val a

theorem canonical_two {N : ℕ} (E : Finset (Fin N)) (w) (a b : ℕ) :
    startsTwo a b w.val ↔ if a∈edges E then b=a+1 ∧ starts a (canonicalEquiv E w).val
      else startsTwo a b (canonicalEquiv E w).val := by
  rw [←startsTwo_expand (edges_desc E),marked_expand_val]

abbrev MarkedWord {N : ℕ} (E : Finset (Fin N)) := {w : Word // w.Perm (alphabet N) ∧ ∀ e∈edges E, succession e w}

theorem head_no_incoming {N : ℕ} {E : Finset (Fin N)} {w : MarkedWord E} {a : ℕ} (hw : starts a w.val) :
    ∀ i∈E, i.val+2≠a := by
  intro i hi eq
  have head := starts_mem ((canonical_starts E w a).mp hw)
  have mem := (canonicalEquiv E w).property.mem_iff.mp head
  have miss := (contract_mem.mp mem).2 (i.val+1) (mem_edges.mpr ⟨i,hi,rfl⟩)
  omega

theorem second_no_incoming {N : ℕ} {E : Finset (Fin N)} {w : MarkedWord E} {a b : ℕ}
    (hw : startsTwo a b w.val) (skip : b≠a+1) : a∉edges E ∧ ∀ i∈E, i.val+2≠b := by
  have h := (canonical_two E w a b).mp hw
  by_cases active : a∈edges E
  · simp [active,skip] at h
  · simp only [active,if_false] at h
    refine ⟨active,?_⟩
    intro i hi eq
    have mem := (canonicalEquiv E w).property.mem_iff.mp (startsTwo_mem h).2
    have miss := (contract_mem.mp mem).2 (i.val+1) (mem_edges.mpr ⟨i,hi,rfl⟩)
    omega

theorem first_rank {N : ℕ} {E : Finset (Fin N)} {w : MarkedWord E} {a : ℕ} (hw : starts a w.val) (ha : a ≤ N+1) :
    ((contract (edges E) (alphabet N)).filter (·<a)).length =
      a-1-(E.filter fun i => i.val<a-1).card := by
  rw [canonical_rank E a ha]
  congr 2
  apply Finset.filter_congr
  intro i hi
  have miss := head_no_incoming (E:=E) hw i hi
  omega

/-- Once the first head is fixed, only later heads strictly below it can
contribute any additional left-to-right minima. -/
theorem below_filter (t a : ℕ) (w : Word) (h : t ≤ a) :
    below t (w.filter (·<a)) = below t w := by
  induction w generalizing t with
  | nil => rfl
  | cons x w ih =>
    by_cases keep : x<a
    · simp only [List.filter_cons,decide_eq_true_eq,keep,if_true,below]
      rw [ih _ (by omega)]
    · have lo : t ≤ x := by omega
      simp [List.filter_cons,keep,below,min_eq_left lo,if_neg (not_lt.mpr lo),ih _ h]

theorem left_record_weight {N : ℕ} {E : Finset (Fin N)} {w : MarkedWord E} {a : ℕ} {r : Word}
    (head : (canonicalEquiv E w).val = a::r) :
    ((positions w.val).filter (leftMin w.val)).length = 1 + below a (r.filter (·<a)) := by
  have bound : ∀ x∈w.val, x<N+2 := by
    intro x hx
    have mem := w.property.1.mem_iff.mp hx
    obtain ⟨i,hi,hx'⟩ := List.mem_range'.mp mem
    omega
  have ma : a∈w.val := starts_mem ((canonical_starts E w a).mpr ⟨r,head⟩)
  have ha := bound a ma
  rw [←below_eq_left_count _ _ bound,←marked_below (edges E) (alphabet N) (edges_desc E)
    (List.nodup_range' 1) (alphabet_marks E) w (N+2)]
  change below (N+2) (canonicalEquiv E w).val=_
  rw [head,below,if_pos ha,min_eq_right (by omega),below_filter a a r le_rfl]

end Vincular.Runs

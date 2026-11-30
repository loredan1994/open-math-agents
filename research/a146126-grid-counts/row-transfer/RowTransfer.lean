import OMAReductions.R_oeis_a146126_R1
import Mathlib

/-!
# Exact row transfer for A146126
The catalogue reduction and binary-window equivalence are due to Mapika
(upstream PR 53393), building on R. H. Hardin's sequence. The use of adjacent
rows as states was inspired by jleguina's A210406/A210100 and ivillar's A208284
formalizations. theSoenke also investigated row profiles for this sequence.
Here the state combines outstanding neighbour requirements, the two boundary
row signatures, and three remaining five-cell window budgets.
-/

section
/-! ## RowBoundary -/
/-! A row transfer for R. H. Hardin's grids. The general approach of representing
a grid by successive row states is also used in the accepted A210406 proof by
@jleguina (PR #87963) and the A208284 proof by @ivillar (PR #58751).
Here the extra information retained is which cells must match the following row. -/
namespace HardinRowBoundary

abbrev Row (n : ℕ) := Fin n → Bool

def horizontal {n} (r : Row n) (i : Fin n) : Prop :=
  ∃ j : Fin n, (j.val+1=i.val ∨ i.val+1=j.val) ∧ r j=r i

def agrees {n} (neighbor : Option (Row n)) (r : Row n) (i : Fin n) : Prop :=
  ∃ s, neighbor=some s ∧ s i=r i

def required {n} (above : Option (Row n)) (r : Row n) : Set (Fin n) :=
  {i | ¬(horizontal r i ∨ agrees above r i)}

def valid {n} (above : Option (Row n)) (r : Row n) (below : Option (Row n)) : Prop :=
  ∀ i, horizontal r i ∨ agrees above r i ∨ agrees below r i

theorem valid_iff {n} (above : Option (Row n)) (r : Row n) (below : Option (Row n)) :
    valid above r below ↔ ∀ i ∈ required above r, agrees below r i := by
  classical
  unfold valid required
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h i
    have hi := h i
    tauto
  · intro h i
    have hi := h i
    tauto

/-- Above rows with identical unsatisfied positions admit the same next row,
including the case where the current row is last. -/
theorem same_extensions {n} {a b : Option (Row n)} (r : Row n)
    (h : required a r = required b r) :
    {next : Option (Row n) | valid a r next} = {next | valid b r next} := by
  ext next
  simp only [Set.mem_ofPred_eq,valid_iff,h]

/-- The adjacency check on the whole remaining board with a fixed preceding row. -/
def completes {n} (above : Option (Row n)) (last : Row n) : List (Row n) → Prop
  | [] => valid above last none
  | row :: rest => valid above last (some row) ∧ completes (some last) row rest

/-- The same predicate evaluated by remembering only positions still needing a match. -/
def accepts {n} (last : Row n) (need : Set (Fin n)) : List (Row n) → Prop
  | [] => ∀ i ∈ need, agrees none last i
  | row :: rest => (∀ i ∈ need, agrees (some row) last i) ∧
      accepts row (required (some last) row) rest

theorem completes_iff_accepts {n} (rows : List (Row n)) (above : Option (Row n))
    (last : Row n) : completes above last rows ↔ accepts last (required above last) rows := by
  induction rows generalizing above last with
  | nil => exact valid_iff above last none
  | cons row rest ih =>
    simp only [completes, accepts, valid_iff, ih]

/-- Identical states permit exactly the same suffixes of any chosen length. -/
theorem suffixes_eq {n} {a b : Option (Row n)} (r : Row n)
    (h : required a r = required b r) (k : ℕ) :
    {tail : List (Row n) | tail.length = k ∧ completes a r tail} =
      {tail | tail.length = k ∧ completes b r tail} := by
  ext tail
  simp only [Set.mem_ofPred_eq, completes_iff_accepts, h]


/-- Sum of one column-window signature over consecutive rows. -/
def window (f : ℕ → ℕ) (start width : ℕ) : ℕ :=
  ∑ i ∈ Finset.range width, f (start + i)

theorem slide (f : ℕ → ℕ) (s k : ℕ) :
    window f s k + f (s+k) = f s + window f (s+1) k := by
  induction k with
  | zero => simp [window]
  | succ k ih =>
    simp only [window, Finset.sum_range_succ] at ih ⊢
    rw [ih]
    simp [Nat.add_comm, Nat.add_left_comm]

/-- All three vertical placements give the prescribed total precisely when the
first placement does and each of the two boundary rows matches in weight. -/
theorem three_windows (f : ℕ → ℕ) (k t : ℕ) :
    (window f 0 k = t ∧ window f 1 k = t ∧ window f 2 k = t) ↔
    (window f 0 k = t ∧ f k = f 0 ∧ f (k+1) = f 1) := by
  have h0 := slide f 0 k
  have h1 := slide f 1 k
  simp only [Nat.zero_add, Nat.reduceAdd] at h0 h1
  rw [Nat.add_comm 1 k] at h1
  omega

end HardinRowBoundary
end

section
/-! ## Transfer -/
namespace HardinRowBoundary.Transfer

variable {R S : Type} [Fintype R]

/-- Evaluate a deterministic row transition on a prescribed suffix. -/
def follows (step : S → R → Option S) (endOK : S → Bool) (s : S) : List R → Bool
  | [] => endOK s
  | r :: rs => match step s r with
    | none => false
    | some t => follows step endOK t rs

/-- Sum the contributions of all next states; failed transitions contribute zero. -/
def count (step : S → R → Option S) (endOK : S → Bool) (s : S) : ℕ → ℕ
  | 0 => if endOK s then 1 else 0
  | k+1 => ∑ r : R, match step s r with
    | none => 0
    | some t => count step endOK t k

/-- The transfer counts each accepted row sequence once, including empty suffixes. -/
theorem count_sum (step : S → R → Option S) (endOK : S → Bool) (k : ℕ) (s : S) :
    count step endOK s k =
      ∑ rows : Fin k → R, if follows step endOK s (List.ofFn rows) then 1 else 0 := by
  classical
  induction k generalizing s with
  | zero => simp [count, follows]
  | succ k ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => R)).sum_comp]
    rw [Fintype.sum_prod_type]
    unfold count
    apply Finset.sum_congr rfl
    intro r _
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, follows]
    cases h : step s r with
    | none => simp
    | some t => simpa using ih t

theorem count_card (step : S → R → Option S) (endOK : S → Bool) (k : ℕ) (s : S) :
    count step endOK s k = Nat.card {rows : Fin k → R //
      follows step endOK s (List.ofFn rows) = true} := by
  classical
  rw [count_sum, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

end HardinRowBoundary.Transfer
end

section
/-! ## Spend -/
namespace HardinRowBoundary.Transfer

abbrev Signature := Fin 3 → ℕ
inductive Instruction where
  | spend
  | equal (target : Signature)

abbrev Account := List Instruction × Signature

def debit {R : Type} (w : R → Signature) (s : Account) (r : R) : Option Account :=
  match s.1 with
  | [] => none
  | .equal target :: rest => if w r = target then some (rest,s.2) else none
  | .spend :: rest => if ∀ c, w r c ≤ s.2 c then
      some (rest, fun c => s.2 c - w r c) else none

def paid (s : Account) : Bool := s.1.isEmpty && decide (∀ c, s.2 c = 0)

def bill {R : Type} (w : R → Signature) (rows : List R) (c : Fin 3) : ℕ :=
  (rows.map (fun r => w r c)).sum

theorem debit_correct {R : Type} (w : R → Signature) (prefixRows : List R)
    (x y : R) (first second cap : Signature) :
    follows (debit w) paid
      (List.replicate prefixRows.length .spend ++ [.equal first,.equal second],cap)
      (prefixRows ++ [x,y]) = true ↔
    (∀ c, bill w prefixRows c = cap c) ∧ w x = first ∧ w y = second := by
  induction prefixRows generalizing cap with
  | nil =>
    simp only [List.length_nil, List.replicate_zero, List.nil_append]
    by_cases hx : w x = first <;> by_cases hy : w y = second <;>
      simp [follows, debit, paid, bill, hx, hy, eq_comm (a := (0 : ℕ))]
  | cons r rs ih =>
    simp only [List.length_cons, List.replicate_succ, List.cons_append, follows, debit]
    by_cases h : ∀ c, w r c ≤ cap c
    · simp only [h, if_true]
      change (follows (debit w) paid
        (List.replicate rs.length .spend ++ [.equal first,.equal second],fun c => cap c - w r c)
        (rs ++ [x,y]) = true) ↔ _
      rw [ih]
      simp only [bill, List.map_cons, List.sum_cons]
      constructor
      · rintro ⟨hr,hx,hy⟩
        exact ⟨fun c => by have := hr c; have := h c; omega,hx,hy⟩
      · rintro ⟨hr,hx,hy⟩
        exact ⟨fun c => by have := hr c; omega,hx,hy⟩
    · simp only [h, if_false, Bool.false_eq_true, false_iff]
      rintro ⟨hr,_,_⟩
      apply h
      intro c
      have := hr c
      simp only [bill, List.map_cons, List.sum_cons] at this
      omega

def joint {R S T : Type} (left : S → R → Option S) (right : T → R → Option T)
    (st : S × T) (r : R) : Option (S × T) := do
  let s ← left st.1 r
  let t ← right st.2 r
  return (s,t)

theorem joint_correct {R S T : Type} (left : S → R → Option S)
    (right : T → R → Option T) (a : S → Bool) (b : T → Bool)
    (s : S) (t : T) (rows : List R) :
    follows (joint left right) (fun p => a p.1 && b p.2) (s,t) rows =
      (follows left a s rows && follows right b t rows) := by
  induction rows generalizing s t with
  | nil => rfl
  | cons r rs ih =>
    cases h : left s r <;> cases h' : right t r <;> simp [joint, follows, h, h', ih]

end HardinRowBoundary.Transfer
end

section
/-! ## FastBudget -/
namespace HardinRowBoundary.Transfer

structure Triple where
  left : ℕ
  center : ℕ
  right : ℕ
  deriving DecidableEq, Hashable, Inhabited, Repr

namespace Triple

def value (t : Triple) : Signature := ![t.left,t.center,t.right]

def read (s : Signature) : Triple := ⟨s 0,s 1,s 2⟩

@[simp] theorem value_read (s : Signature) : (read s).value = s := by
  funext c
  fin_cases c <;> rfl

@[simp] theorem read_value (t : Triple) : read t.value = t := by cases t; rfl

theorem value_inj {a b : Triple} : a.value=b.value ↔ a=b :=
  ⟨fun h => by simpa using congrArg read h, congrArg value⟩

def fits (r cap : Triple) : Bool :=
  decide (r.left ≤ cap.left) && decide (r.center ≤ cap.center) && decide (r.right ≤ cap.right)

theorem fits_spec (r cap : Triple) : fits r cap = true ↔ ∀ c, r.value c ≤ cap.value c := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨a,b⟩,d⟩ c => by fin_cases c <;> assumption, fun h => ⟨⟨h 0,h 1⟩,h 2⟩⟩

def sub (cap r : Triple) : Triple := ⟨cap.left-r.left,cap.center-r.center,cap.right-r.right⟩
theorem sub_spec (cap r : Triple) : (sub cap r).value = fun c => cap.value c-r.value c := by
  funext c
  fin_cases c <;> rfl

end Triple

/-- With the two final row signatures fixed, a countdown replaces the list
of spending instructions. Two remaining rows mark the first comparison. -/
structure Till where
  remaining : ℕ
  first : Triple
  second : Triple
  capacity : Triple
  deriving DecidableEq, Hashable, Inhabited, Repr

def script (t : Till) : Account :=
  let ops := match t.remaining with
  | 0 => []
  | 1 => [.equal t.second.value]
  | m+2 => List.replicate m .spend ++ [.equal t.first.value,.equal t.second.value]
  (ops,t.capacity.value)

def fastDebit {R} (w : R → Triple) (t : Till) (r : R) : Option Till :=
  match t.remaining with
  | 0 => none
  | 1 => if w r = t.second then some {t with remaining := 0} else none
  | 2 => if w r = t.first then some {t with remaining := 1} else none
  | m+3 => if (w r).fits t.capacity then
      some {t with remaining := m+2, capacity := t.capacity.sub (w r)} else none

def fastPaid (t : Till) : Bool := decide (t.remaining = 0 ∧ t.capacity = ⟨0,0,0⟩)

theorem fastDebit_spec {R} (w : R → Triple) (t : Till) (r : R) :
    (fastDebit w t r).map script = debit (fun a => (w a).value) (script t) r := by
  obtain ⟨m,a,b,c⟩ := t
  match m with
  | 0 => rfl
  | 1 => simp [fastDebit, script, debit, Triple.value_inj]
  | 2 => simp [fastDebit, script, debit, Triple.value_inj]
  | m+3 =>
    simp only [fastDebit,script, List.replicate_succ, List.cons_append, debit, Triple.fits_spec]
    by_cases h : ∀ i, (w r).value i ≤ c.value i <;> simp [h,script,Triple.sub_spec]

theorem fastPaid_spec (t : Till) : fastPaid t = paid (script t) := by
  obtain ⟨m,a,b,c⟩ := t
  have zero : (∀ i, c.value i = 0) ↔ c=⟨0,0,0⟩ :=
    ⟨fun h => by have he : c.value = (⟨0,0,0⟩ : Triple).value :=
                    funext fun i => by fin_cases i <;> apply h
                 exact Triple.value_inj.mp he,
     fun h i => by subst c; fin_cases i <;> rfl⟩
  match m with
  | 0 => simp [fastPaid,paid,script,zero]
  | 1 => simp [fastPaid,paid,script]
  | m+2 => simp [fastPaid,paid,script]

end HardinRowBoundary.Transfer
end

section
/-! ## Registered -/
namespace HardinRowBoundary

open OMA.S_oeis_a146126

def prev {n : ℕ} (i : Fin n) : Option (Fin n) :=
  if h : 0 < i.val then some ⟨i.val-1, by omega⟩ else none

def nextRow {n : ℕ} (i : Fin n) : Option (Fin n) :=
  if h : i.val+1 < n then some ⟨i.val+1,h⟩ else none

theorem prev_some {n : ℕ} (i k : Fin n) : prev i = some k ↔ k.val+1 = i.val := by
  unfold prev
  split <;> simp [Fin.ext_iff] <;> omega

theorem next_some {n : ℕ} (i k : Fin n) : nextRow i = some k ↔ i.val+1 = k.val := by
  unfold nextRow
  split <;> simp [Fin.ext_iff] <;> omega

theorem agrees_map {n : ℕ} (rows : Fin n → Row n) (o : Option (Fin n)) (i j : Fin n) :
    agrees (o.map rows) (rows i) j ↔ ∃ k, o = some k ∧ rows k j = rows i j := by
  cases o <;> simp [agrees]

/-- Relate the equal-neighbour predicate from the registered OEIS statement to
the row transition, including both edges. -/
theorem registered_adj {n : ℕ} (rows : Fin n → Row n) :
    (∀ p : Fin n × Fin n, ∃ q, Adj p q ∧ rows q.1 q.2 = rows p.1 p.2) ↔
    ∀ i, valid ((prev i).map rows) (rows i) ((nextRow i).map rows) := by
  simp only [valid, horizontal, agrees_map, prev_some, next_some]
  constructor
  · intro h i j
    obtain ⟨⟨k,l⟩,ha,he⟩ := h (i,j)
    rcases ha with ⟨hrow,hl⟩ | ⟨hcol,hk⟩
    · change i = k at hrow
      subst k
      exact Or.inl ⟨l,hl.symm,he⟩
    · change j = l at hcol
      subst l
      rcases hk with hk|hk
      · exact Or.inr (Or.inr ⟨k,hk,he⟩)
      · exact Or.inr (Or.inl ⟨k,hk,he⟩)
  · intro h ⟨i,j⟩
    rcases h i j with ⟨l,hl,he⟩ | ⟨k,hk,he⟩ | ⟨k,hk,he⟩
    · exact ⟨(i,l),Or.inl ⟨rfl,hl.symm⟩,he⟩
    · exact ⟨(k,j),Or.inr ⟨rfl,Or.inr hk⟩,he⟩
    · exact ⟨(k,j),Or.inr ⟨rfl,Or.inl hk⟩,he⟩


def asRows {n : ℕ} (s : Finset (Fin n × Fin n)) (i : Fin n) : Row n :=
  fun j => decide ((i,j) ∈ s)

def rowBudgets {n : ℕ} (s : Finset (Fin n × Fin n)) : Prop :=
  let w (c : ℕ) := Finset.univ.filter fun p : Fin n × Fin n =>
    0 ≤ p.1.val ∧ p.1.val < 0+(n-2) ∧ c ≤ p.2.val ∧ p.2.val < c+(n-2)
  let row (i c : ℕ) := s.filter fun p =>
    p.1.val=i ∧ c ≤ p.2.val ∧ p.2.val < c+(n-2)
  ∀ c ≤ 2, (w c ∩ s).card = 5 ∧ ∀ i < 2, (row i c).card = (row (i+(n-2)) c).card

/-- Direct connection to the catalogue sequence, using Mapika's accepted
source_row_count for the binary and window reductions. -/
theorem registered_row_count {n : ℕ} (hn : 4 ≤ n) :
    OMA.S_oeis_a146126.a n = Nat.card {s : Finset (Fin n × Fin n) //
      rowBudgets s ∧ ∀ i, valid ((prev i).map (asRows s)) (asRows s i)
        ((nextRow i).map (asRows s))} := by
  refine (SquareWindows.source_row_count hn).trans (Nat.card_congr
    (Equiv.subtypeEquivRight fun s => ?_))
  change (rowBudgets s ∧ ∀ p : Fin n × Fin n, ∃ q, Adj p q ∧ (q ∈ s ↔ p ∈ s)) ↔ _
  apply and_congr_right
  intro _
  rw [← registered_adj]
  simp [asRows]

end HardinRowBoundary
end

section
/-! ## ListBridge -/
namespace HardinRowBoundary

private theorem indexed_suffix {w n : ℕ} (rows : Fin n → Row w)
    (k : ℕ) (i : Fin n) (hk : i.val + 1 + k = n) :
    (∀ j : Fin n, i.val ≤ j.val →
      valid ((prev j).map rows) (rows j) ((nextRow j).map rows)) ↔
    completes ((prev i).map rows) (rows i)
      (List.ofFn fun t : Fin k => rows ⟨i.val+1+t.val, by have := t.isLt; omega⟩) := by
  induction k generalizing i with
  | zero =>
    have hnext : nextRow i = none := by simp [nextRow, show ¬ i.val+1<n by omega]
    simp only [List.ofFn_zero, completes]
    constructor
    · intro h
      simpa [hnext] using h i (le_refl _)
    · intro h j hij
      have he : j = i := Fin.ext (by have := j.isLt; omega)
      simpa [he, hnext] using h
  | succ k ih =>
    let t : Fin n := ⟨i.val+1, by omega⟩
    have hn : nextRow i = some t := (next_some i t).2 rfl
    have hp : prev t = some i := (prev_some t i).2 rfl
    have ht : t.val+1+k=n := by dsimp [t]; omega
    have hi := ih t ht
    rw [List.ofFn_succ]
    simp only [completes]
    have htail :
        (List.ofFn fun j : Fin k => rows ⟨i.val+1+j.succ.val, by have := j.isLt; omega⟩) =
        (List.ofFn fun j : Fin k => rows ⟨t.val+1+j.val, by have := j.isLt; omega⟩) := by
      congr 1
      funext j
      congr 1
      apply Fin.ext
      dsimp [t]
      omega
    dsimp only [Fin.val_zero, Nat.add_zero]
    rw [htail]
    change _ ↔ valid ((prev i).map rows) (rows i) (some (rows t)) ∧ _
    rw [hp] at hi
    simp only [Option.map_some] at hi
    rw [← hi]
    constructor
    · intro h
      exact ⟨by simpa [hn] using h i (le_refl _), fun j hj => h j (by dsimp [t] at hj; omega)⟩
    · rintro ⟨hf,hr⟩ j hj
      by_cases he : i.val = j.val
      · have he' : i = j := Fin.ext he
        subst j
        simpa [hn] using hf
      · exact hr j (by dsimp [t]; omega)

/-- The indexed adjacency constraints on all rows, in their original order, are
exactly the recursive first-row-plus-suffix test. The row width is arbitrary. -/
theorem indexed_iff_completes {w k : ℕ} (rows : Fin (k+1) → Row w) :
    (∀ i, valid ((prev i).map rows) (rows i) ((nextRow i).map rows)) ↔
      completes none (rows 0) (List.ofFn fun j : Fin k => rows j.succ) := by
  have e : (List.ofFn fun j : Fin k => rows ⟨1+j.val, by have := j.isLt; omega⟩) =
      List.ofFn (fun j : Fin k => rows j.succ) := by
    congr 1
    funext j
    apply congrArg rows
    apply Fin.ext
    dsimp
    omega
  rw [← e]
  simpa [prev] using indexed_suffix rows k (0 : Fin (k+1)) (by simp [Nat.add_comm])

theorem indexed_iff_accepts {w k : ℕ} (rows : Fin (k+1) → Row w) :
    (∀ i, valid ((prev i).map rows) (rows i) ((nextRow i).map rows)) ↔
      accepts (rows 0) (required none (rows 0)) (List.ofFn fun j : Fin k => rows j.succ) :=
  (indexed_iff_completes rows).trans (completes_iff_accepts _ _ _)


end HardinRowBoundary
end

section
/-! ## AdjMachine -/
namespace HardinRowBoundary.AdjMachine

abbrev State (w : ℕ) := Option (Row w × Row w)

/-- Store a bit precisely for the cells that must agree with the next row. -/
def needMask {w} (above : Option (Row w)) (last : Row w) : Row w := fun i =>
  !(decide (∃ j : Fin w, (j.val+1=i.val ∨ i.val+1=j.val) ∧ last j=last i)) &&
  !(match above with | none => false | some a => decide (a i = last i))

theorem needMask_spec {w} (above : Option (Row w)) (last : Row w) (i : Fin w) :
    needMask above last i = true ↔ i ∈ required above last := by
  cases above <;> simp [needMask, required, agrees, horizontal, not_or]

def fills {w} (last mask row : Row w) : Bool :=
  decide (∀ i, mask i = true → last i = row i)

def clear {w} (mask : Row w) : Bool := decide (∀ i, mask i = false)

def step {w} : State w → Row w → Option (State w)
  | none, row => some (some (row, needMask none row))
  | some (last, mask), row =>
    if fills last mask row then some (some (row, needMask (some last) row)) else none

def finish {w} : State w → Bool
  | none => true
  | some (_, mask) => clear mask

theorem fills_spec {w} (above : Option (Row w)) (last row : Row w) :
    fills last (needMask above last) row = true ↔ valid above last (some row) := by
  rw [valid_iff]
  simp only [fills, decide_eq_true_eq, needMask_spec]
  constructor
  · intro h i hi
    exact ⟨row, rfl, (h i hi).symm⟩
  · intro h i hi
    obtain ⟨r, e, hv⟩ := h i hi
    cases e
    exact hv.symm

theorem clear_spec {w} (above : Option (Row w)) (last : Row w) :
    clear (needMask above last) = true ↔ valid above last none := by
  rw [valid_iff]
  simp only [clear, decide_eq_true_eq]
  constructor
  · intro h i hi
    have := (needMask_spec above last i).2 hi
    rw [h i] at this
    contradiction
  · intro h i
    cases hv : needMask above last i with
    | false => rfl
    | true =>
      obtain ⟨r, e, _⟩ := h i ((needMask_spec above last i).1 hv)
      cases e

theorem follows_some {w} (above : Option (Row w)) (last : Row w) (rs : List (Row w)) :
    Transfer.follows step finish (some (last, needMask above last)) rs = true ↔
    completes above last rs := by
  induction rs generalizing above last with
  | nil => exact clear_spec above last
  | cons row rest ih =>
    by_cases hf : fills last (needMask above last) row = true
    · simp [Transfer.follows, step, hf, completes, (fills_spec above last row).1 hf, ih]
    · simp [Transfer.follows, step, hf, completes, mt (fills_spec above last row).2 hf]

theorem follows_start {w} (first : Row w) (rs : List (Row w)) :
    Transfer.follows step finish none (first :: rs) = true ↔ completes none first rs :=
  follows_some none first rs

theorem follows_ofFn {w k} (rows : Fin (k+1) → Row w) :
    Transfer.follows step finish none (List.ofFn rows) = true ↔
    ∀ i, valid ((prev i).map rows) (rows i) ((nextRow i).map rows) := by
  rw [List.ofFn_succ, follows_start]
  exact (indexed_iff_completes rows).symm


end HardinRowBoundary.AdjMachine
end

section
/-! ## PackedAdj -/
namespace HardinRowBoundary.PackedAdj

def decode {w} (x : BitVec w) : Row w := fun i => x.getLsbD i

def left {w} (x : BitVec w) : BitVec w :=
  ~~~(x ^^^ (x <<< (1 : ℕ))) &&& (BitVec.allOnes w <<< (1 : ℕ))

def right {w} (x : BitVec w) : BitVec w :=
  ~~~(x ^^^ (x >>> (1 : ℕ))) &&& (BitVec.allOnes w >>> (1 : ℕ))

def lackHorizontal {w} (x : BitVec w) : BitVec w := ~~~(left x ||| right x)

private theorem left_spec {w} (x : BitVec w) (i : Fin w) :
    (left x).getLsbD i = true ↔ 0 < i.val ∧ x.getLsbD (i.val-1) = x.getLsbD i := by
  by_cases h : 0 < i.val
  · have hl : ¬ i.val < 1 := by omega
    have ht : i.val - 1 < w := by have := i.isLt; omega
    cases hb : x.getLsbD i <;> cases hc : x.getLsbD (i.val-1) <;>
      simp [-BitVec.getLsbD_eq_getElem, left, i.isLt, h, hl, ht, hb, hc]
  · have he : i.val < 1 := by omega
    simp [-BitVec.getLsbD_eq_getElem, left, i.isLt, h, he]

private theorem right_spec {w} (x : BitVec w) (i : Fin w) :
    (right x).getLsbD i = true ↔ i.val+1 < w ∧ x.getLsbD (i.val+1) = x.getLsbD i := by
  by_cases h : i.val+1 < w
  · cases hb : x.getLsbD i <;> cases hc : x.getLsbD (i.val+1) <;>
      simp [-BitVec.getLsbD_eq_getElem, right, i.isLt, Nat.add_comm 1 i.val, h, hb, hc]
  · simp [-BitVec.getLsbD_eq_getElem, right, i.isLt, Nat.add_comm 1 i.val, h]

theorem matches_spec {w} (x : BitVec w) (i : Fin w) :
    (left x ||| right x).getLsbD i = true ↔ horizontal (decode x) i := by
  simp only [BitVec.getLsbD_or, Bool.or_eq_true, left_spec, right_spec, horizontal]
  constructor
  · rintro (⟨hi,hm⟩ | ⟨hi,hm⟩)
    · exact ⟨⟨i.val-1, by have := i.isLt; omega⟩, Or.inl (by dsimp; omega), hm⟩
    · exact ⟨⟨i.val+1, hi⟩, Or.inr rfl, hm⟩
  · rintro ⟨j, (h|h), hv⟩
    · refine Or.inl ⟨by omega, ?_⟩
      change x.getLsbD j.val = x.getLsbD i.val at hv
      rwa [show i.val-1=j.val by omega]
    · refine Or.inr ⟨by have := j.isLt; omega, ?_⟩
      rw [h]
      exact hv

def need {w} (above : Option (BitVec w)) (last : BitVec w) : BitVec w :=
  match above with
  | none => lackHorizontal last
  | some a => lackHorizontal last &&& (a ^^^ last)

theorem need_spec {w} (above : Option (BitVec w)) (last : BitVec w) :
    decode (need above last) = AdjMachine.needMask (above.map decode) (decode last) := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [AdjMachine.needMask_spec]
  change (need above last).getLsbD i = true ↔ ¬ (horizontal (decode last) i ∨ agrees _ _ _)
  rw [← matches_spec]
  cases above with
  | none =>
    cases h : (left last ||| right last).getLsbD i <;>
      simp only [need, lackHorizontal, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and, h] <;>
      simp [agrees]
  | some a =>
    cases h : (left last ||| right last).getLsbD i <;>
      cases ha : a.getLsbD i <;> cases hl : last.getLsbD i <;>
      simp only [need, lackHorizontal, BitVec.getLsbD_and, BitVec.getLsbD_not, i.isLt, decide_true,
        Bool.true_and, BitVec.getLsbD_xor, h, ha, hl] <;> simp [-BitVec.getLsbD_eq_getElem, agrees, decode, ha, hl]

def fills {w} (last mask row : BitVec w) : Bool := decide (((last ^^^ row) &&& mask) = 0)

theorem fills_spec {w} (last mask row : BitVec w) :
    fills last mask row = AdjMachine.fills (decode last) (decode mask) (decode row) := by
  apply Bool.eq_iff_iff.mpr
  change (decide (((last ^^^ row) &&& mask) = 0) = true) ↔
    (decide (∀ i : Fin w, mask.getLsbD i = true → last.getLsbD i = row.getLsbD i) = true)
  rw [decide_eq_true_eq, decide_eq_true_eq, BitVec.eq_of_getLsbD_eq_iff]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  constructor
  · intro h i hi
    have hp := h i.val i.isLt
    rw [hi] at hp
    cases h₁ : last.getLsbD i <;> cases h₂ : row.getLsbD i <;> simp_all
  · intro h j hj
    have hp := h ⟨j,hj⟩
    dsimp at hp
    cases h₁ : last.getLsbD j <;> cases h₂ : row.getLsbD j <;> cases hm : mask.getLsbD j <;> simp_all



def encode {w} (r : Row w) : BitVec w :=
  (BitVec.ofBoolListLE (List.ofFn r)).cast (List.length_ofFn (f := r))

@[simp] theorem decode_encode {w} (r : Row w) : decode (encode r) = r := by
  funext i
  simp only [decode, encode, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, dite_true, Option.getD_some]

theorem decode_injective {w} : Function.Injective (@decode w) := by
  intro x y h
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  exact congrFun h ⟨i,hi⟩

def rowEquiv (w : ℕ) : BitVec w ≃ Row w where
  toFun := decode
  invFun := encode
  left_inv := fun x => decode_injective (decode_encode (decode x))
  right_inv := decode_encode

abbrev State (w : ℕ) := Option (BitVec w × BitVec w)

def decodeState {w} (s : State w) : AdjMachine.State w :=
  s.map fun p => (decode p.1, decode p.2)

def step {w} : State w → BitVec w → Option (State w)
  | none, row => some (some (row, need none row))
  | some (last,mask), row =>
    if fills last mask row then some (some (row, need (some last) row)) else none

def finish {w} : State w → Bool
  | none => true
  | some (_,mask) => decide (mask=0)

theorem step_spec {w} (s : State w) (row : BitVec w) :
    (step s row).map decodeState = AdjMachine.step (decodeState s) (decode row) := by
  rcases s with _ | ⟨last,mask⟩
  · simp [step, decodeState, AdjMachine.step, need_spec]
  · simp only [step, decodeState, Option.map_some, AdjMachine.step, fills_spec]
    split <;> simp [decodeState, need_spec]

theorem finish_spec {w} (s : State w) : finish s = AdjMachine.finish (decodeState s) := by
  rcases s with _ | ⟨last,mask⟩
  · rfl
  · apply Bool.eq_iff_iff.mpr
    change (decide (mask=0) = true) ↔ (decide (∀ j : Fin w, mask.getLsbD j=false) = true)
    rw [decide_eq_true_eq, decide_eq_true_eq, BitVec.eq_of_getLsbD_eq_iff]
    constructor
    · intro h j
      simpa using h j.val j.isLt
    · intro h i hi
      simpa using h ⟨i,hi⟩

theorem follows_spec {w} (s : State w) (rows : List (BitVec w)) :
    Transfer.follows step finish s rows =
      Transfer.follows AdjMachine.step AdjMachine.finish (decodeState s) (rows.map decode) := by
  induction rows generalizing s with
  | nil => exact finish_spec s
  | cons r rs ih =>
    simp only [List.map_cons, Transfer.follows, ← step_spec]
    cases e : step s r with
    | none => rfl
    | some t => exact ih t

theorem registered {w k} (rows : Fin (k+1) → BitVec w) :
    Transfer.follows step finish none (List.ofFn rows) = true ↔
    ∀ i, valid ((prev i).map (fun j => decode (rows j))) (decode (rows i))
      ((nextRow i).map (fun j => decode (rows j))) := by
  rw [follows_spec, List.map_ofFn]
  exact AdjMachine.follows_ofFn _

end HardinRowBoundary.PackedAdj
end

section
/-! ## Budgets -/
namespace HardinRowBoundary

/-- Number of occupied columns in the length-n-2 slice of a single row. -/
def rowWeight {n : ℕ} (r : Row n) (c : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin n => c ≤ j.val ∧ j.val < c+(n-2) ∧ r j = true).card

/-- Extending a board by empty rows makes its signatures indexed by naturals. -/
def weightAt {n : ℕ} (rows : Fin n → Row n) (i c : ℕ) : ℕ :=
  if h : i < n then rowWeight (rows ⟨i,h⟩) c else 0

def signatureBudgets {n : ℕ} (rows : Fin n → Row n) : Prop :=
  ∀ c ≤ 2, (∑ i ∈ Finset.range (n-2), weightAt rows i c) = 5 ∧
    ∀ i < 2, weightAt rows i c = weightAt rows (i+(n-2)) c

private def rowSlice {n : ℕ} (s : Finset (Fin n × Fin n)) (i c : ℕ) :=
  s.filter fun p => p.1.val = i ∧ c ≤ p.2.val ∧ p.2.val < c+(n-2)

private def topWindow {n : ℕ} (s : Finset (Fin n × Fin n)) (c : ℕ) :=
  (Finset.univ.filter fun p : Fin n × Fin n =>
    0 ≤ p.1.val ∧ p.1.val < 0+(n-2) ∧ c ≤ p.2.val ∧ p.2.val < c+(n-2)) ∩ s

private theorem rowSlice_card {n : ℕ} (s : Finset (Fin n × Fin n)) (i c : ℕ) :
    (rowSlice s i c).card = weightAt (asRows s) i c := by
  unfold weightAt
  split
  next h =>
    refine Finset.card_bij' (fun p _ => p.2) (fun j _ => (⟨i,h⟩,j)) ?_ ?_ ?_ (by simp)
    · rintro ⟨a,b⟩ hp
      simp only [rowSlice, Finset.mem_filter] at hp
      have he : a = ⟨i,h⟩ := Fin.ext hp.2.1
      subst a
      simp [asRows, hp.1, hp.2.2.1, hp.2.2.2]
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, asRows, decide_eq_true_eq] at hj
      exact Finset.mem_filter.mpr ⟨hj.2.2,rfl,hj.1,hj.2.1⟩
    · rintro ⟨a,b⟩ hp
      obtain ⟨_,he,_⟩ := Finset.mem_filter.mp hp
      congr 1
      exact Fin.ext he.symm
  next h =>
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hi := (Finset.mem_filter.mp hp).2.1
    have := p.1.isLt
    omega

private theorem topWindow_card {n : ℕ} (s : Finset (Fin n × Fin n)) (c : ℕ) :
    (topWindow s c).card = ∑ i ∈ Finset.range (n-2), weightAt (asRows s) i c := by
  have hm : ((topWindow s c : Finset _) : Set (Fin n × Fin n)).MapsTo
      (fun p => p.1.val) (Finset.range (n-2)) := by
    intro p hp
    simp [topWindow] at hp
    exact Finset.mem_range.mpr hp.1.1
  rw [Finset.card_eq_sum_card_fiberwise hm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← rowSlice_card]
  congr 1
  ext p
  simp only [topWindow, rowSlice, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_inter, Nat.zero_le, Nat.zero_add, Finset.mem_range] at *
  constructor
  · tauto
  · rintro ⟨hmem,hr,hc,hc'⟩
    exact ⟨⟨⟨hr ▸ hi,hc,hc'⟩,hmem⟩,hr⟩

theorem rowBudgets_iff_signatureBudgets {n : ℕ} (s : Finset (Fin n × Fin n)) :
    rowBudgets s ↔ signatureBudgets (asRows s) := by
  change (∀ c ≤ 2, (topWindow s c).card = 5 ∧
    ∀ i < 2, (rowSlice s i c).card = (rowSlice s (i+(n-2)) c).card) ↔ _
  simp only [topWindow_card, rowSlice_card, signatureBudgets]


/-- Reading a mask one row at a time is a bijection on binary boards. -/
def maskEquivRows (n : ℕ) : Finset (Fin n × Fin n) ≃ (Fin n → Row n) where
  toFun := asRows
  invFun rows := Finset.univ.filter fun p => rows p.1 p.2 = true
  left_inv s := by
    ext p
    simp [asRows]
  right_inv rows := by
    funext i j
    simp [asRows]

/-- The registered A146126 count in the row coordinates consumed by a transfer. -/
theorem registered_signature_count {n : ℕ} (hn : 4 ≤ n) :
    OMA.S_oeis_a146126.a n = Nat.card {rows : Fin n → Row n //
      signatureBudgets rows ∧ ∀ i, valid ((prev i).map rows) (rows i)
        ((nextRow i).map rows)} := by
  refine (registered_row_count hn).trans (Nat.card_congr
    ((maskEquivRows n).subtypeEquiv fun s => ?_))
  exact and_congr (rowBudgets_iff_signatureBudgets s) Iff.rfl

end HardinRowBoundary
end

section
/-! ## SignatureList -/
namespace HardinRowBoundary

def weights {n : ℕ} (rows : List (Row n)) (c : ℕ) : List ℕ :=
  rows.map fun r => rowWeight r c

def listBudgets {n : ℕ} (rows : List (Row n)) : Prop :=
  ∀ c ≤ 2, ((weights rows c).take (n-2)).sum = 5 ∧
    ∀ i < 2, (weights rows c).getD i 0 = (weights rows c).getD (i+(n-2)) 0

private theorem getD_weights {n} (rows : Fin n → Row n) (i c : ℕ) :
    (weights (List.ofFn rows) c).getD i 0 = weightAt rows i c := by
  by_cases h : i < n
  · rw [List.getD_eq_getElem _ _ (by simpa [weights] using h)]
    simp [weights, weightAt, h]
  · rw [List.getD_eq_default _ _ (by simpa [weights] using Nat.le_of_not_gt h)]
    simp [weightAt, h]

private theorem sum_take_getD (xs : List ℕ) (m : ℕ) (hm : m ≤ xs.length) :
    (xs.take m).sum = ∑ i ∈ Finset.range m, xs.getD i 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hl : m < xs.length := by omega
    rw [List.sum_take_succ _ _ hl, Finset.sum_range_succ, ih (by omega),
      List.getD_eq_getElem _ _ hl]

theorem signatureBudgets_iff_listBudgets {n : ℕ} (rows : Fin n → Row n) :
    signatureBudgets rows ↔ listBudgets (List.ofFn rows) := by
  unfold listBudgets signatureBudgets
  apply forall_congr' fun c => forall_congr' fun _ => ?_
  have hm : n-2 ≤ (weights (List.ofFn rows) c).length := by simp [weights]
  rw [sum_take_getD _ _ hm]
  simp only [getD_weights]

/-- Expose the two final rows without indexing into a dependent tuple. -/
theorem exists_split_rows {w k : ℕ} (rows : Fin (k+4) → Row w) :
    ∃ (pre : List (Row w)) (x y : Row w), List.ofFn rows = pre ++ [x,y] ∧ pre.length = k+2 := by
  let l := List.ofFn rows
  let pre := l.take (k+2)
  let post := l.drop (k+2)
  have hl : l.length = k+4 := List.length_ofFn
  have hpost : post.length = 2 := by simp [post,hl]
  have decomp (xs : List (Row w)) (h : xs.length = 2) : ∃ x y, xs = [x,y] := by
    cases xs with
    | nil => simp at h
    | cons x xs =>
      cases xs with
      | nil => simp at h
      | cons y ys =>
        have hy : ys = [] := by simpa using h
        exact ⟨x,y,by rw [hy]⟩
  obtain ⟨x,y,hxy⟩ := decomp post hpost
  refine ⟨pre,x,y,?_,?_⟩
  · rw [← hxy]
    exact (List.take_append_drop _ _).symm
  · simp [pre,hl]

theorem exists_row_parts {w k : ℕ} (rows : Fin (k+4) → Row w) :
    ∃ (a b : Row w) (mid : List (Row w)) (x y : Row w),
      mid.length = k ∧ List.ofFn rows = (a :: b :: mid) ++ [x,y] := by
  obtain ⟨pre,x,y,hs,hpre⟩ := exists_split_rows rows
  cases pre with
  | nil => simp at hpre
  | cons a pre =>
    cases pre with
    | nil => simp at hpre
    | cons b mid =>
      exact ⟨a,b,mid,x,y,by simpa using hpre,hs⟩

private theorem budget_split (a b x y : ℕ) (mid : List ℕ) :
    let pre := a :: b :: mid
    (((pre ++ [x,y]).take pre.length).sum = 5 ∧
      ∀ i < 2, (pre ++ [x,y]).getD i 0 = (pre ++ [x,y]).getD (i+pre.length) 0) ↔
    (a :: b :: mid).sum = 5 ∧ a=x ∧ b=y := by
  dsimp only
  set pre := a :: b :: mid
  rw [List.take_left]
  apply and_congr_right
  intro _
  have hlast (i : ℕ) : (pre ++ [x,y]).getD (i+pre.length) 0 = [x,y].getD i 0 := by
    rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel]
  simp only [hlast]
  constructor
  · intro h
    exact ⟨h 0 (by decide),h 1 (by decide)⟩
  · rintro ⟨rfl,rfl⟩ i hi
    interval_cases i <;> rfl

/-- Read the catalogue budgets on the top prefix and two trailing rows. -/
theorem signatureBudgets_split {k : ℕ} (rows : Fin (k+4) → Row (k+4))
    (a b x y : Row (k+4)) (mid : List (Row (k+4))) (hm : mid.length = k)
    (hs : List.ofFn rows = (a :: b :: mid) ++ [x,y]) :
    signatureBudgets rows ↔ ∀ c ≤ 2, (weights (a :: b :: mid) c).sum = 5 ∧
      rowWeight a c = rowWeight x c ∧ rowWeight b c = rowWeight y c := by
  rw [signatureBudgets_iff_listBudgets, hs]
  unfold listBudgets weights
  simp only [List.map_append, List.map_cons, List.map_nil]
  apply forall_congr' fun c => forall_congr' fun _ => ?_
  have he : k+4-2 = (rowWeight a c :: rowWeight b c :: mid.map (fun r => rowWeight r c)).length := by
    simp [hm]
  rw [he]
  exact budget_split _ _ _ _ _

end HardinRowBoundary
end

section
/-! ## PairCount -/
namespace HardinRowBoundary.Transfer

variable {S R : Type} [Fintype R]

def seeded (step : S → R → Option S) (endOK : S → Bool)
    (init : R → R → S) (k : ℕ) : ℕ :=
  ∑ a : R, ∑ b : R,
    match (step (init a b) a).bind (fun s => step s b) with
    | none => 0
    | some t => count step endOK t k

theorem seeded_card (step : S → R → Option S) (endOK : S → Bool)
    (init : R → R → S) (k : ℕ) :
    seeded step endOK init k = Nat.card {rows : Fin (k+2) → R //
      follows step endOK (init (rows 0) (rows 1)) (List.ofFn rows) = true} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    ← (Fin.consEquiv (fun _ : Fin (k+2) => R)).sum_comp, Fintype.sum_prod_type]
  unfold seeded
  apply Finset.sum_congr rfl
  intro a _
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => R)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Fin.cons_one,
    follows]
  cases h : step (init a b) a with
  | none => simp [h]
  | some t =>
    cases h' : step t b with
    | none => simp [h,h']
    | some u => simpa [h,h'] using count_sum step endOK k u

end HardinRowBoundary.Transfer
end

section
/-! ## ExactTransfer -/
namespace HardinRowBoundary.Transfer

def signature {n} (r : Row n) : Signature := fun c => rowWeight r c.val

def account {n} (m : ℕ) (a b : Row n) : Account :=
  (List.replicate m .spend ++ [.equal (signature a),.equal (signature b)],fun _ => 5)

theorem follows_budget {k : ℕ} (rows : Fin (k+4) → Row (k+4)) :
    follows (debit signature) paid (account (k+2) (rows 0) (rows 1)) (List.ofFn rows) = true ↔
      signatureBudgets rows := by
  obtain ⟨a,b,mid,x,y,hm,hs⟩ := exists_row_parts rows
  have ha : rows 0 = a := by
    have := congrArg List.head? hs
    simpa [List.ofFn_succ] using this
  have hb : rows 1 = b := by
    have := congrArg (fun l => l.tail.head?) hs
    simpa [List.ofFn_succ] using this
  have hlen : (a::b::mid).length = k+2 := by simp [hm]
  rw [ha, hb, signatureBudgets_split rows a b x y mid hm hs, hs]
  unfold account
  rw [← hlen, debit_correct]
  constructor
  · rintro ⟨hcap,hx,hy⟩ c hc
    let j : Fin 3 := ⟨c,by omega⟩
    exact ⟨hcap j, (congrFun hx j).symm,(congrFun hy j).symm⟩
  · intro h
    refine ⟨fun c => (h c (by omega)).1,?_,?_⟩
    · funext c
      exact (h c (by omega)).2.1.symm
    · funext c
      exact (h c (by omega)).2.2.symm

/-- Executable row recurrence for the exact sequence. The first two signatures
specify the final two; the adjacency state and three residual budgets govern
each intervening choice. -/
def hardinCount (k : ℕ) : ℕ :=
  seeded (R := Row (k+4)) (joint AdjMachine.step (debit signature))
    (fun p => AdjMachine.finish p.1 && paid p.2)
    (fun a b => (none, account (k+2) a b)) (k+2)

theorem exact_transfer (k : ℕ) : OMA.S_oeis_a146126.a (k+4) = hardinCount k := by
  rw [registered_signature_count (by omega), hardinCount, seeded_card]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro rows
  rw [joint_correct, Bool.and_eq_true, AdjMachine.follows_ofFn, follows_budget]
  exact and_comm

end HardinRowBoundary.Transfer
end

section
/-! ## PackedWeight -/
namespace HardinRowBoundary.PackedAdj

/-- Mask for the n-2 consecutive columns starting at c. -/
def windowMask (n c : ℕ) : BitVec n :=
  ((BitVec.allOnes (n-2)).setWidth n) <<< c

def weight {n} (r : BitVec n) (c : ℕ) : ℕ :=
  (r &&& windowMask n c).cpop.toNat

private theorem pop_sum {n} (r : BitVec n) (k : ℕ) :
    r.cpopNatRec k 0 = ∑ j ∈ Finset.range k, (r.getLsbD j).toNat := by
  induction k with
  | zero => simp [BitVec.cpopNatRec]
  | succ k ih =>
    rw [BitVec.cpopNatRec_succ, Nat.zero_add, BitVec.cpopNatRec_eq, ih, Finset.sum_range_succ]

theorem windowMask_spec {n c} (i : Fin n) :
    (windowMask n c).getLsbD i = true ↔ c ≤ i.val ∧ i.val < c+(n-2) := by
  simp only [windowMask, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not]
  have := i.isLt
  omega

theorem weight_spec {n} (r : BitVec n) (c : ℕ) : weight r c = rowWeight (decode r) c := by
  rw [weight, BitVec.toNat_cpop, pop_sum, ← Fin.sum_univ_eq_sum_range]
  unfold rowWeight
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp only [BitVec.getLsbD_and, decode]
  by_cases h : c ≤ i.val ∧ i.val < c+(n-2)
  · have hm := (windowMask_spec (c:=c) i).2 h
    by_cases hb : r.getLsbD i = true
    · simp [-BitVec.getLsbD_eq_getElem, hm, h.1, h.2, hb]
    · have hf := Bool.eq_false_iff.mpr hb
      simp [-BitVec.getLsbD_eq_getElem, hm, h.1, h.2, hf]
  · have hm : (windowMask n c).getLsbD i = false := by
      cases hx : (windowMask n c).getLsbD i with
      | false => rfl
      | true => exact (h ((windowMask_spec i).1 hx)).elim
    have hno : ¬ (c ≤ i.val ∧ i.val < c+(n-2) ∧ r.getLsbD i = true) :=
      fun hh => h ⟨hh.1,hh.2.1⟩
    simp [-BitVec.getLsbD_eq_getElem, hm, hno]


def bitNat {n} (r : BitVec n) (j : ℕ) : ℕ := (r.getLsbD j).toNat

private theorem window_eq_weight {n} (r : BitVec n) (c : ℕ) :
    window (bitNat r) c (n-2) = rowWeight (decode r) c := by
  let bits := (Finset.range (n-2)).filter fun j => r.getLsbD (c+j) = true
  calc
    _ = bits.card := by
      rw [Finset.card_filter]
      unfold window bitNat
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : r.getLsbD (c+j) = true
      · simp [h]
      · simp [Bool.eq_false_iff.mpr h]
    _ = _ := by
      unfold rowWeight
      refine Finset.card_bij' (fun j hj =>
        (⟨c+j, BitVec.lt_of_getLsbD (Finset.mem_filter.mp hj).2⟩ : Fin n))
        (fun i _ => i.val-c) ?_ ?_ ?_ ?_
      · intro j hj
        obtain ⟨hj,hb⟩ := Finset.mem_filter.mp hj
        have ht := Finset.mem_range.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, hb⟩
      · intro i hi
        obtain ⟨_,hc,hu,hb⟩ := Finset.mem_filter.mp hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩
        rwa [show c+(i.val-c)=i.val by omega]
      · intro j hj
        dsimp
        omega
      · intro i hi
        have hc := (Finset.mem_filter.mp hi).2.1
        exact Fin.ext (by dsimp; omega)

/-- All three signatures share the first window's population count. Each
slide changes the total only at its two endpoints. -/
def triple {n} (r : BitVec n) : ℕ × ℕ × ℕ :=
  let a := r.cpopNatRec (n-2) 0
  let b := a + bitNat r (n-2) - bitNat r 0
  let c := b + bitNat r (1+(n-2)) - bitNat r 1
  (a,b,c)

def packedSignature {n} (r : BitVec n) : Transfer.Signature :=
  let t := triple r
  ![t.1,t.2.1,t.2.2]

theorem triple_spec {n} (r : BitVec n) :
    triple r = (rowWeight (decode r) 0, rowWeight (decode r) 1, rowWeight (decode r) 2) := by
  have h0 : r.cpopNatRec (n-2) 0 = window (bitNat r) 0 (n-2) := by
    simp [pop_sum, window, bitNat]
  have h1 := slide (bitNat r) 0 (n-2)
  have h2 := slide (bitNat r) 1 (n-2)
  simp only [Nat.zero_add, Nat.reduceAdd] at h1 h2
  simp only [triple, h0, ← window_eq_weight, Prod.mk.injEq, true_and]
  constructor <;> omega

theorem packedSignature_spec {n} (r : BitVec n) :
    packedSignature r = Transfer.signature (decode r) := by
  funext i
  fin_cases i <;> simp [packedSignature, triple_spec, Transfer.signature]

end HardinRowBoundary.PackedAdj
end

section
/-! ## PackedSum -/
namespace HardinRowBoundary.PackedSum

/-- Visit each unsigned mask below k in descending order, retaining only the running total. -/
def loop {w} (f : BitVec w → ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k+1, acc => loop f k (acc + f (.ofNat w k))

def sum {w} (f : BitVec w → ℕ) : ℕ := loop f (2^w) 0

theorem loop_spec {w} (f : BitVec w → ℕ) (k acc : ℕ) :
    loop f k acc = acc + ∑ j ∈ Finset.range k, f (.ofNat w j) := by
  induction k generalizing acc with
  | zero => simp [loop]
  | succ k ih => rw [loop, ih, Finset.sum_range_succ]; omega

/-- Concrete list/array loops may use ascending indices, since addition commutes. -/
theorem list_range_spec {w} (f : BitVec w → ℕ) (k acc : ℕ) :
    (List.range k).foldl (fun a j => a + f (.ofNat w j)) acc =
      acc + ∑ j ∈ Finset.range k, f (.ofNat w j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, Nat.add_assoc]

theorem array_range_spec {w} (f : BitVec w → ℕ) :
    (Array.range (2^w)).foldl (fun a j => a + f (.ofNat w j)) 0 = sum f := by
  rw [← Array.foldl_toList]
  simp [sum, loop_spec, list_range_spec]

theorem sum_spec {w} [Fintype (BitVec w)] (f : BitVec w → ℕ) :
    sum f = ∑ r : BitVec w, f r := by
  rw [sum, loop_spec, Nat.zero_add, ← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ j : Fin (2^w), f (BitVec.equivFin.symm j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg f (BitVec.ofNat_finVal j)
    _ = _ := BitVec.equivFin.toEquiv.symm.sum_comp f

theorem row_sum_spec {w} (f : Row w → ℕ) :
    sum (fun r => f (PackedAdj.decode r)) = ∑ r : Row w, f r := by
  let _ : Fintype (BitVec w) := Fintype.ofEquiv _ BitVec.equivFin.toEquiv.symm
  rw [sum_spec]
  exact (PackedAdj.rowEquiv w).sum_comp f


/-- Keep each legal successor once per mask producing it. Multiple masks may reach
the same successor, so the result intentionally retains multiplicities. -/
def successors {w} {S : Type} (step : S → BitVec w → Option S) (s : S) : List S :=
  (List.range (2^w)).filterMap fun j => step s (.ofNat w j)

private theorem filterMap_sum {A S : Type} (move : A → Option S) (value : S → ℕ)
    (xs : List A) : ((xs.filterMap move).map value).sum =
      (xs.map fun x => (move x).elim 0 value).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : move x <;> simp [h, ih]

private theorem range_map_sum (f : ℕ → ℕ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ j ∈ Finset.range k, f j := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem successors_sum {w} {S : Type} (step : S → BitVec w → Option S)
    (s : S) (value : S → ℕ) :
    ((successors step s).map value).sum = sum (fun r => (step s r).elim 0 value) := by
  rw [successors, filterMap_sum, range_map_sum, sum, loop_spec, Nat.zero_add]

end HardinRowBoundary.PackedSum
end

section
/-! ## Memo -/
namespace HardinRowBoundary.Memo

/-- Repeated successor states carry their multiplicity in this list. -/
def paths {S : Type} (edges : S → List S) (finish : S → ℕ) (s : S) : ℕ → ℕ
  | 0 => finish s
  | k+1 => ((edges s).map (fun t => paths edges finish t k)).sum

variable {S : Type} [BEq S] [Hashable S]
abbrev Cache (S : Type) [BEq S] [Hashable S] := Std.HashMap (ℕ × S) ℕ

private def collect {C : Type} (f : S → C → ℕ × C) : List S → ℕ → C → ℕ × C
  | [], total, cache => (total,cache)
  | s :: rest, total, cache =>
    let (v,next) := f s cache
    collect f rest (total+v) next

private theorem collect_good {C : Type} (good : C → Prop) (f : S → C → ℕ × C)
    (value : S → ℕ) (hf : ∀ s c, good c → (f s c).1 = value s ∧ good (f s c).2)
    (rows : List S) (total : ℕ) (cache : C) (hc : good cache) :
    (collect f rows total cache).1 = total + (rows.map value).sum ∧
    good (collect f rows total cache).2 := by
  induction rows generalizing total cache with
  | nil => simpa [collect] using hc
  | cons s rs ih =>
    obtain ⟨hv,ht⟩ := hf s cache hc
    simpa [collect,hv,Nat.add_assoc] using ih (total+(f s cache).1) (f s cache).2 ht

def cached (edges : S → List S) (finish : S → ℕ) : ℕ → S → Cache S → ℕ × Cache S
  | 0, s, cache => (finish s, cache)
  | k+1, s, cache =>
    match cache[(k+1,s)]? with
    | some v => (v,cache)
    | none =>
      let (v,next) := collect (cached edges finish k) (edges s) 0 cache
      (v,next.insert (k+1,s) v)

def safe (edges : S → List S) (finish : S → ℕ) (cache : Cache S) : Prop :=
  ∀ k s v, cache[(k,s)]? = some v → v = paths edges finish s k

theorem cached_correct [LawfulBEq S] (edges : S → List S) (finish : S → ℕ)
    (k : ℕ) (s : S) (cache : Cache S) (hc : safe edges finish cache) :
    (cached edges finish k s cache).1 = paths edges finish s k ∧
    safe edges finish (cached edges finish k s cache).2 := by
  induction k generalizing s cache with
  | zero => exact ⟨rfl,hc⟩
  | succ k ih =>
    cases h : cache[(k+1,s)]? with
    | some v => simpa [cached,h] using And.intro (hc _ _ _ h) hc
    | none =>
      obtain ⟨hv,ht⟩ := collect_good (safe edges finish) (cached edges finish k)
        (fun t => paths edges finish t k) ih (edges s) 0 cache hc
      simp only [Nat.zero_add] at hv
      simp only [cached,h]
      constructor
      · exact hv
      · intro j t v hget
        rw [Std.HashMap.getElem?_insert] at hget
        by_cases he : (k+1,s) = (j,t)
        · cases he
          simpa [paths, Option.some.inj (by simpa using hget : some _ = some v)] using hv
        · simp [beq_iff_eq,he] at hget
          exact ht j t v hget

theorem from_empty [LawfulBEq S] (edges : S → List S) (finish : S → ℕ) (k : ℕ) (s : S) :
    (cached edges finish k s ∅).1 = paths edges finish s k :=
  (cached_correct edges finish k s ∅ (fun _ _ _ h => by simp at h)).1


/-- Use the same cache for all siblings. Multiple occurrences of a seed still
contribute separately to the sum. -/
def many (edges : S → List S) (finish : S → ℕ) (k : ℕ) (seeds : List S) : ℕ :=
  (collect (cached edges finish k) seeds 0 ∅).1

theorem many_correct [LawfulBEq S] (edges : S → List S) (finish : S → ℕ) (k : ℕ)
    (seeds : List S) : many edges finish k seeds =
      (seeds.map (fun s => paths edges finish s k)).sum := by
  have h := collect_good (safe edges finish) (cached edges finish k)
    (fun s => paths edges finish s k) (cached_correct edges finish k) seeds 0 ∅
    (fun _ _ _ h => by simp at h)
  simpa [many] using h.1

end HardinRowBoundary.Memo
end

section
/-! ## PackedPaths -/
namespace HardinRowBoundary.PackedSum

/-- The list recurrence serving as the memoizer's specification is the exact
transfer count over the finite row alphabet. -/
theorem paths_count {w} [Fintype (BitVec w)] {S : Type}
    (step : S → BitVec w → Option S) (finish : S → Bool) (s : S) (k : ℕ) :
    Memo.paths (successors step) (fun t => if finish t then 1 else 0) s k =
      Transfer.count step finish s k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [Memo.paths, successors_sum, sum_spec, Transfer.count]
    apply Finset.sum_congr rfl
    intro r _
    cases h : step s r with
    | none => rfl
    | some t => exact ih t

theorem cached_count {w} [Fintype (BitVec w)] {S : Type} [BEq S] [LawfulBEq S] [Hashable S]
    (step : S → BitVec w → Option S) (finish : S → Bool) (s : S) (k : ℕ) :
    (Memo.cached (successors step) (fun t => if finish t then 1 else 0) k s ∅).1 =
      Transfer.count step finish s k :=
  (Memo.from_empty _ _ _ _).trans (paths_count step finish s k)

end HardinRowBoundary.PackedSum
end

section
/-! ## PackedCount -/
namespace HardinRowBoundary.PackedCount
open Transfer

abbrev State (w : ℕ) := PackedAdj.State w × Till

def triple {w} (r : BitVec w) : Triple :=
  let t := PackedAdj.triple r
  ⟨t.1,t.2.1,t.2.2⟩

theorem triple_value {w} (r : BitVec w) : (triple r).value = signature (PackedAdj.decode r) :=
  PackedAdj.packedSignature_spec r

def step {w} : State w → BitVec w → Option (State w) :=
  joint PackedAdj.step (fastDebit triple)

def finish {w} (s : State w) := PackedAdj.finish s.1 && fastPaid s.2

def init {w} (a b : BitVec w) : State w := (none,⟨w,triple a,triple b,⟨5,5,5⟩⟩)

theorem map_budget {w} (t : Till) (rows : List (BitVec w)) :
    follows (fastDebit triple) fastPaid t rows =
    follows (debit signature) paid (script t) (rows.map PackedAdj.decode) := by
  induction rows generalizing t with
  | nil => exact fastPaid_spec t
  | cons r rs ih =>
    have e := fastDebit_spec triple t r
    have h : debit (fun a => (triple a).value) (script t) r =
        debit signature (script t) (PackedAdj.decode r) := by
      simp only [debit, triple_value]
    rw [h] at e
    simp only [List.map_cons, follows, ← e]
    cases h' : fastDebit triple t r with
    | none => rfl
    | some u => exact ih u

theorem packed_ok {k : ℕ} (rows : Fin (k+4) → BitVec (k+4)) :
    follows step finish (init (rows 0) (rows 1)) (List.ofFn rows) = true ↔
    let decoded := fun i => PackedAdj.decode (rows i)
    signatureBudgets decoded ∧ ∀ i, valid ((prev i).map decoded) (decoded i)
      ((nextRow i).map decoded) := by
  dsimp only
  unfold step finish init
  rw [joint_correct, Bool.and_eq_true, PackedAdj.registered, map_budget,List.map_ofFn]
  have h : script ⟨k+4,triple (rows 0),triple (rows 1),⟨5,5,5⟩⟩ =
        account (k+2) (PackedAdj.decode (rows 0)) (PackedAdj.decode (rows 1)) := by
    simp only [account,script,triple_value]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [h]
  have hb := follows_budget (PackedAdj.decode ∘ rows)
  exact ⟨fun h => ⟨hb.mp h.2,h.1⟩,fun h => ⟨h.2,hb.mpr h.1⟩⟩

local instance {w} : Fintype (BitVec w) :=
  Fintype.ofEquiv (Fin (2^w)) BitVec.equivFin.toEquiv.symm

theorem exact_seeded (k : ℕ) :
    OMA.S_oeis_a146126.a (k+4) = seeded (R := BitVec (k+4)) step finish init (k+2) := by
  rw [registered_signature_count (by omega), seeded_card]
  symm
  apply Nat.card_congr
  exact (Equiv.piCongrRight (fun _ => PackedAdj.rowEquiv (k+4))).subtypeEquiv (packed_ok (k:=k))

/-- Iterate row seeds as numbers and cache the number of suffixes at each state. -/
def evaluate (k : ℕ) : ℕ :=
  PackedSum.sum (w := k+4) fun a => PackedSum.sum fun b =>
    match (step (init a b) a).bind (fun s => step s b) with
    | none => 0
    | some t => (Memo.cached (PackedSum.successors step)
        (fun s => if finish s then 1 else 0) (k+2) t ∅).1

theorem exact_evaluate (k : ℕ) : OMA.S_oeis_a146126.a (k+4) = evaluate k := by
  rw [exact_seeded, seeded, evaluate,PackedSum.sum_spec]
  apply Finset.sum_congr rfl
  intro a _
  rw [PackedSum.sum_spec]
  apply Finset.sum_congr rfl
  intro b _
  cases h : (step (init a b) a).bind (fun s => step s b) with
  | none => rfl
  | some t => exact (PackedSum.cached_count step finish t (k+2)).symm

end HardinRowBoundary.PackedCount
end

section
/-! ## CandidateRows -/
namespace HardinRowBoundary.CandidateRows
open Transfer

private def index (t : Triple) := (t.left*6+t.center)*6+t.right
private def unpack (x : ℕ) : Triple := ⟨x/36, x/6%6, x%6⟩
private def small (t : Triple) := t.left < 6 ∧ t.center < 6 ∧ t.right < 6
private instance (t : Triple) : Decidable (small t) := by unfold small; infer_instance

private theorem index_bound (t : Triple) (h : small t) : index t < 216 := by
  obtain ⟨a,b,c⟩ := t
  simp only [index,small] at *
  omega

private theorem index_roundtrip (t : Triple) (h : small t) : unpack (index t) = t := by
  obtain ⟨a,b,c⟩ := t
  simp only [index,unpack,small,Triple.mk.injEq] at *
  omega

abbrev Tagged (R : Type) := R × Triple
abbrev Buckets (R : Type) := Vector (List (Tagged R)) 216

structure Table (R : Type) where
  all : List (Tagged R)
  exactRows : Buckets R
  fittingRows : Buckets R

private def group {R} (all : List (Tagged R)) (p : Triple → Triple → Bool) : Buckets R :=
  Vector.ofFn fun i => all.filter fun x => p x.2 (unpack i.val)

private def equal (a b : Triple) : Bool := decide (a=b)

def prepare {w} (weight : BitVec w → Triple) : Table (BitVec w) :=
  let all := (List.range (2^w)).map fun j =>
    let r := BitVec.ofNat w j
    (r,weight r)
  ⟨all,group all equal,group all Triple.fits⟩

private def lookup {R} (tab : Buckets R) (all : List (Tagged R))
    (p : Triple → Triple → Bool) (k : Triple) : List (Tagged R) :=
  if h : small k then tab[index k]'(by exact index_bound k h)
  else all.filter fun x => p x.2 k

private theorem lookup_group {R} (all : List (Tagged R)) (p : Triple → Triple → Bool) (k : Triple) :
    lookup (group all p) all p k = all.filter (fun x => p x.2 k) := by
  by_cases h : small k <;> simp [lookup,group,h,index_roundtrip k]

/-- Select the precomputed exact or upper-bound bucket for the remaining budget. -/
def candidates {R} (tab : Table R) (t : Till) : List (Tagged R) :=
  match t.remaining with
  | 0 => []
  | 1 => lookup tab.exactRows tab.all equal t.second
  | 2 => lookup tab.exactRows tab.all equal t.first
  | _+3 => lookup tab.fittingRows tab.all Triple.fits t.capacity

private def allowed (t : Till) (a : Triple) : Bool :=
  match t.remaining with
  | 0 => false
  | 1 => equal a t.second
  | 2 => equal a t.first
  | _+3 => a.fits t.capacity

private theorem candidates_prepare {w} (weight : BitVec w → Triple) (t : Till) :
    candidates (prepare weight) t =
      (prepare weight).all.filter (fun x => allowed t x.2) := by
  obtain ⟨n,a,b,c⟩ := t
  match n with
  | 0 => simp [candidates,allowed]
  | 1 => exact lookup_group _ _ _
  | 2 => exact lookup_group _ _ _
  | n+3 => exact lookup_group _ _ _

private def applyRow {R S} (left : S → R → Option S) (s : S × Till)
    (x : Tagged R) : Option (S × Till) :=
  joint (fun a r => left a r.1) (fastDebit Prod.snd) s x

private theorem rejected {R S} (left : S → R → Option S) (s : S × Till) (x : Tagged R)
    (h : allowed s.2 x.2 = false) : applyRow left s x = none := by
  obtain ⟨s,⟨n,a,b,c⟩⟩ := s
  cases he : left s x.1 with
  | none => simp [applyRow,joint,he]
  | some v =>
    match n with
    | 0 => simp [applyRow,joint,he,fastDebit]
    | 1 => simpa [applyRow,joint,he,fastDebit,allowed,equal] using h
    | 2 => simpa [applyRow,joint,he,fastDebit,allowed,equal] using h
    | n+3 => simpa [applyRow,joint,he,fastDebit,allowed] using h

private theorem filter_rejected {A B} (p : A → Bool) (f : A → Option B)
    (h : ∀ x, p x = false → f x = none) (xs : List A) :
    (xs.filter p).filterMap f = xs.filterMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x with
    | false => simp [hp,h x hp,ih]
    | true => cases hf : f x <;> simp [hp,hf,ih]

def edges {w S} (tab : Table (BitVec w)) (left : S → BitVec w → Option S)
    (s : S × Till) : List (S × Till) :=
  (candidates tab s.2).filterMap (applyRow left s)

theorem edges_prepare {w S} (weight : BitVec w → Triple) (left : S → BitVec w → Option S)
    (s : S × Till) : edges (prepare weight) left s =
      PackedSum.successors (joint left (fastDebit weight)) s := by
  rw [edges, candidates_prepare, filter_rejected _ _ (rejected left s)]
  unfold prepare PackedSum.successors
  rw [List.filterMap_map]
  rfl


/-- On the last spending row, leave exactly zero capacity. Remaining
instructions only compare signatures, so any other branch will finish unpaid. -/
def closingDebit {R} (weight : R → Triple) (t : Till) (r : R) : Option Till :=
  if t.remaining = 3 ∧ weight r ≠ t.capacity then none else fastDebit weight t r

private theorem supported {R S} (left : S → R → Option S) (right : Till → R → Option Till)
    {s u : S × Till} {r : R} (h : joint left right s r = some u) : right s.2 r = some u.2 := by
  cases ha : left s.1 r <;> cases hb : right s.2 r <;> simp [joint,ha,hb] at h
  cases h
  rfl

private theorem residual {R} (w : R → Triple) {t u : Till} {r : R}
    (ht : t.remaining ≤ 2) (h : fastDebit w t r = some u) :
    u.remaining ≤ 2 ∧ u.capacity = t.capacity := by
  obtain ⟨n,a,b,c⟩ := t
  match n with
  | 0 => simp [fastDebit] at h
  | 1 =>
    by_cases he : w r=b <;> simp [fastDebit,he] at h
    subst u
    exact ⟨by simp,rfl⟩
  | 2 =>
    by_cases he : w r=a <;> simp [fastDebit,he] at h
    subst u
    exact ⟨by simp,rfl⟩
  | n+3 => simp at ht

private theorem unpaid {R S} [Fintype R] (left : S → R → Option S) (wt : R → Triple)
    (endAdj : S → Bool) (s : S × Till) (k : ℕ)
    (hn : s.2.remaining ≤ 2) (hc : s.2.capacity ≠ ⟨0,0,0⟩) :
    count (joint left (fastDebit wt)) (fun u => endAdj u.1 && fastPaid u.2) s k = 0 := by
  induction k generalizing s with
  | zero => simp [count,fastPaid,hc]
  | succ k ih =>
    rw [count]
    apply Finset.sum_eq_zero
    intro r _
    cases h : joint left (fastDebit wt) s r with
    | none => rfl
    | some u =>
      obtain ⟨hu,he⟩ := residual wt hn (supported left _ h)
      exact ih u hu (he ▸ hc)

private theorem after_last {R} (wt : R → Triple) {r : R} {t u : Till}
    (hr : t.remaining = 3) (hne : wt r ≠ t.capacity) (h : fastDebit wt t r = some u) :
    u.remaining ≤ 2 ∧ u.capacity ≠ ⟨0,0,0⟩ := by
  obtain ⟨n,a,b,c⟩ := t
  change n=3 at hr
  subst n
  simp only [fastDebit] at h
  split at h
  next hf =>
    cases h
    refine ⟨by change 2 ≤ 2; rfl,?_⟩
    intro he
    apply hne
    change c.sub (wt r) = ⟨0,0,0⟩ at he
    have hf' : (wt r).fits c = true := hf
    generalize wt r = x at hf' he ⊢
    obtain ⟨i,j,k⟩ := x
    obtain ⟨l,m,n⟩ := c
    simp [Triple.fits, Triple.sub] at he hf'
    congr <;> omega
  next => simp at h

theorem closing_count {R S} [Fintype R] (left : S → R → Option S) (wt : R → Triple)
    (endAdj : S → Bool) (s : S × Till) (k : ℕ) :
    count (joint left (closingDebit wt)) (fun u => endAdj u.1 && fastPaid u.2) s k =
    count (joint left (fastDebit wt)) (fun u => endAdj u.1 && fastPaid u.2) s k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [count]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hb : s.2.remaining = 3 ∧ wt r ≠ s.2.capacity
    · have he : joint left (closingDebit wt) s r = none := by
        cases ha : left s.1 r <;> simp [joint,ha,closingDebit,hb]
      rw [he]
      cases h : joint left (fastDebit wt) s r with
      | none => rfl
      | some u =>
        obtain ⟨hn,hc⟩ := after_last wt hb.1 hb.2 (supported left _ h)
        exact (unpaid left wt endAdj u k hn hc).symm
    · have he : joint left (closingDebit wt) s r = joint left (fastDebit wt) s r := by
        cases ha : left s.1 r <;> simp [joint,ha,closingDebit,hb]
      rw [he]
      cases h : joint left (fastDebit wt) s r with
      | none => rfl
      | some u => exact ih u


/-- Consume rows from the exact-capacity bucket for the final spending row. -/
def closingEdges {w S} (tab : Table (BitVec w)) (left : S → BitVec w → Option S)
    (s : S × Till) : List (S × Till) :=
  if s.2.remaining=3 then
    (lookup tab.exactRows tab.all equal s.2.capacity).filterMap (applyRow left s)
  else edges tab left s

theorem closingEdges_prepare {w S} (wt : BitVec w → Triple) (left : S → BitVec w → Option S)
    (s : S × Till) : closingEdges (prepare wt) left s =
      PackedSum.successors (joint left (closingDebit wt)) s := by
  by_cases hn : s.2.remaining = 3
  · simp only [closingEdges, hn, if_true, prepare, lookup_group, List.filterMap_filter,
      List.filterMap_map, PackedSum.successors]
    apply congrArg (fun f => (List.range (2^w)).filterMap f)
    funext j
    let r := BitVec.ofNat w j
    change (if equal (wt r) s.2.capacity then applyRow left s (r, wt r) else none) =
      joint left (closingDebit wt) s r
    by_cases he : wt r = s.2.capacity
    · simp only [equal,he,decide_true,if_true]
      rw [← he]
      cases h : left s.1 r <;> simp [applyRow, joint, h, closingDebit, he]
      rw [← he]
      rfl
    · cases h : left s.1 r <;> simp [equal, he, joint,h,closingDebit,hn]
  · rw [closingEdges, if_neg hn, edges_prepare, PackedSum.successors, PackedSum.successors]
    apply congrArg (fun f => (List.range (2^w)).filterMap f)
    funext j
    cases h : left s.1 (.ofNat w j) <;> simp [joint,h,closingDebit,hn]


theorem closing_paths {w S} (left : S → BitVec w → Option S) (wt : BitVec w → Triple)
    (endAdj : S → Bool) (s : S × Till) (k : ℕ) :
    Memo.paths (closingEdges (prepare wt) left)
      (fun u => if endAdj u.1 && fastPaid u.2 then 1 else 0) s k =
    Memo.paths (edges (prepare wt) left)
      (fun u => if endAdj u.1 && fastPaid u.2 then 1 else 0) s k := by
  let _ : Fintype (BitVec w) := Fintype.ofEquiv _ BitVec.equivFin.toEquiv.symm
  have hc := funext (closingEdges_prepare wt left)
  have he := funext (edges_prepare wt left)
  rw [hc, he, PackedSum.paths_count, PackedSum.paths_count]
  exact closing_count left wt endAdj s k

end HardinRowBoundary.CandidateRows
end

section
/-! ## SharedCount -/
namespace HardinRowBoundary.PackedCount
open Transfer

def seed {w} (a b : BitVec w) : Option (State w) :=
  (step (init a b) a).bind fun s => step s b

def masks (w : ℕ) : List (BitVec w) :=
  PackedSum.successors (fun (_ : BitVec w) r => some r) 0

def seeds (w : ℕ) : List (State w) := (masks w).flatMap fun a => PackedSum.successors (fun _ b => seed a b) (init a a)

theorem seeds_sum {w} (f : State w → ℕ) :
    ((seeds w).map f).sum = PackedSum.sum (fun a : BitVec w =>
      PackedSum.sum fun b => (seed a b).elim 0 f) := by
  unfold seeds
  simp only [List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
  change ((masks w).map (fun a => ((PackedSum.successors (fun _ b => seed a b) (init a a)).map f).sum)).sum = _
  simp only [PackedSum.successors_sum, masks]
  rfl

def accepted {w} (s : State w) : ℕ := if finish s then 1 else 0

def shared (k : ℕ) : ℕ :=
  let tab := CandidateRows.prepare (w := k+4) triple
  Memo.many (CandidateRows.edges tab PackedAdj.step) accepted (k+2) (seeds (k+4))

theorem exact_shared (k : ℕ) : OMA.S_oeis_a146126.a (k+4) = shared k := by
  rw [exact_evaluate, shared, Memo.many_correct, seeds_sum]
  have he : CandidateRows.edges (CandidateRows.prepare (w := k+4) triple) PackedAdj.step =
      PackedSum.successors step := funext (CandidateRows.edges_prepare _ _)
  rw [he]
  unfold evaluate
  congr 1
  funext a
  congr 1
  funext b
  unfold seed
  cases h : (step (init a b) a).bind (fun s => step s b) with
  | none => rfl
  | some t => exact Memo.from_empty _ _ _ _

end HardinRowBoundary.PackedCount
end

section
/-! ## Grouped -/
namespace HardinRowBoundary.PackedCount

def bucket {w} (a : BitVec w) : Fin 216 :=
  let t := triple a
  ⟨((t.left*6+t.center)*6+t.right)%216, Nat.mod_lt _ (by decide)⟩

def groupSeeds (w : ℕ) (g : Fin 216) : List (State w) :=
  ((masks w).filter (fun r => bucket r == g)).flatMap
    fun a => PackedSum.successors (fun _ b => seed a b) (init a a)

private theorem filter_total {A} (f : A → ℕ) (p : A → Bool) (xs : List A) :
    ((xs.filter p).map f).sum = (xs.map (fun x => if p x then f x else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h, ih]

theorem group_sum {w} (f : State w → ℕ) (g : Fin 216) :
    ((groupSeeds w g).map f).sum = PackedSum.sum (fun a : BitVec w =>
      if bucket a = g then PackedSum.sum (fun b => (seed a b).elim 0 f) else 0) := by
  unfold groupSeeds
  simp only [List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
  rw [filter_total]
  simp only [PackedSum.successors_sum, masks, beq_iff_eq]
  rfl

theorem partition {w} (f : State w → ℕ) :
    (∑ g : Fin 216, ((groupSeeds w g).map f).sum) = ((seeds w).map f).sum := by
  let _ : Fintype (BitVec w) := Fintype.ofEquiv _ BitVec.equivFin.toEquiv.symm
  simp only [group_sum, seeds_sum, PackedSum.sum_spec]
  rw [Finset.sum_comm]
  simp

def grouped (k : ℕ) : ℕ :=
  let tab := CandidateRows.prepare (w := k+4) triple
  ∑ g : Fin 216, Memo.many (CandidateRows.closingEdges tab PackedAdj.step) accepted
     (k+2) (groupSeeds (k+4) g)

theorem exact_grouped (k : ℕ) : OMA.S_oeis_a146126.a (k+4) = grouped k := by
  rw [exact_shared, shared, Memo.many_correct, grouped]
  simp only [Memo.many_correct]
  rw [partition]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  exact (CandidateRows.closing_paths PackedAdj.step triple PackedAdj.finish s (k+2)).symm

end HardinRowBoundary.PackedCount
end

section
/-! ## KernelCache -/
namespace HardinRowBoundary.KernelCache

open Memo (paths)

/-- A bucket carries its actual key. Collisions only discard an older memoized
entry; querying a colliding key never changes the answer. -/
abbrev Cache (S : Type) := Std.TreeMap ℕ ((ℕ × S) × ℕ)

variable {S : Type} [DecidableEq S]

def read (code : ℕ → S → ℕ) (cache : Cache S) (k : ℕ) (s : S) : Option ℕ :=
  match cache[code k s]? with
  | none => none
  | some (key,v) => if key = (k,s) then some v else none

private def collect {C : Type} (f : S → C → ℕ × C) : List S → ℕ → C → ℕ × C
  | [], total, cache => (total,cache)
  | s :: rest, total, cache =>
    let (v,next) := f s cache
    collect f rest (total+v) next

private theorem collect_good {C : Type} (good : C → Prop) (f : S → C → ℕ × C)
    (value : S → ℕ) (hf : ∀ s c, good c → (f s c).1 = value s ∧ good (f s c).2)
    (rows : List S) (total : ℕ) (cache : C) (hc : good cache) :
    (collect f rows total cache).1 = total + (rows.map value).sum ∧
    good (collect f rows total cache).2 := by
  induction rows generalizing total cache with
  | nil => simpa [collect] using hc
  | cons s rs ih =>
    obtain ⟨hv,ht⟩ := hf s cache hc
    simpa [collect,hv,Nat.add_assoc] using ih (total+(f s cache).1) (f s cache).2 ht


def cached (code : ℕ → S → ℕ) (edges : S → List S) (finish : S → ℕ) :
    ℕ → S → Cache S → ℕ × Cache S
  | 0, s, cache => (finish s, cache)
  | k+1, s, cache =>
    match read code cache (k+1) s with
    | some v => (v,cache)
    | none =>
      let (v,next) := collect (cached code edges finish k) (edges s) 0 cache
      (v,next.insert (code (k+1) s) ((k+1,s),v))

def safe (code : ℕ → S → ℕ) (edges : S → List S) (finish : S → ℕ) (cache : Cache S) : Prop :=
  ∀ k s v, read code cache k s = some v → v = paths edges finish s k

private theorem safe_insert (code : ℕ → S → ℕ) (edges : S → List S) (finish : S → ℕ)
    (cache : Cache S) (hc : safe code edges finish cache) (k : ℕ) (s : S) (v : ℕ)
    (hv : v = paths edges finish s k) :
    safe code edges finish (cache.insert (code k s) ((k,s),v)) := by
  intro j t u h
  unfold read at h
  rw [Std.TreeMap.getElem?_insert] at h
  by_cases he : compare (code k s) (code j t) = .eq
  · rw [if_pos he] at h
    by_cases eqKey : (k,s) = (j,t)
    · cases eqKey
      have hu : v=u := by simpa using h
      exact hu ▸ hv
    · simp [eqKey] at h
  · rw [if_neg he] at h
    exact hc j t u h

theorem cached_correct (code : ℕ → S → ℕ) (edges : S → List S) (finish : S → ℕ)
    (k : ℕ) (s : S) (cache : Cache S) (hc : safe code edges finish cache) :
    (cached code edges finish k s cache).1 = paths edges finish s k ∧
      safe code edges finish (cached code edges finish k s cache).2 := by
  induction k generalizing s cache with
  | zero => exact ⟨rfl,hc⟩
  | succ k ih =>
    cases h : read code cache (k+1) s with
    | some v => simpa [cached,h] using And.intro (hc _ _ _ h) hc
    | none =>
      obtain ⟨hv,ht⟩ := collect_good (safe code edges finish) (cached code edges finish k)
        (fun t => paths edges finish t k) ih (edges s) 0 cache hc
      simp only [Nat.zero_add] at hv
      simp only [cached,h]
      exact ⟨hv,safe_insert code edges finish _ ht _ _ _ hv⟩

def many (code : ℕ → S → ℕ) (edges : S → List S) (finish : S → ℕ) (k : ℕ) (seeds : List S) : ℕ :=
  (collect (cached code edges finish k) seeds 0 ∅).1

theorem many_correct (code : ℕ → S → ℕ) (edges : S → List S) (finish : S → ℕ) (k : ℕ)
    (seeds : List S) : many code edges finish k seeds =
      (seeds.map (fun s => paths edges finish s k)).sum := by
  have h := collect_good (safe code edges finish) (cached code edges finish k)
    (fun s => paths edges finish s k) (cached_correct code edges finish k) seeds 0 ∅
    (fun _ _ _ h => by simp [read] at h)
  simpa [many] using h.1

/-- Exercise both insertion and retrieval in the kernel. -/
example : many (fun k s : ℕ => 10*k+s) (fun n => [n+1,n+1]) id 2 [0,0] = 16 := by
  decide +kernel

end HardinRowBoundary.KernelCache
end

section
/-! ## KernelShared -/
namespace HardinRowBoundary.PackedCount
open Transfer

private def tripleCode (t : Triple) := (6*t.left+t.center)*6+t.right

/-- The key uses the bounded three-window weights and bit rows. Correctness also
covers a larger key field because KernelCache checks the complete stored state. -/
def stateCode {w} (k : ℕ) (s : State w) : ℕ :=
  let t := s.2
  let b := (((k*(w+1) + t.remaining)*216 + tripleCode t.first)*216 +
    tripleCode t.second)*216 + tripleCode t.capacity
  match s.1 with
  | none => b <<< (2*w+1)
  | some (last,need) => (((b*2+1) <<< w) + last.toNat) <<< w ||| need.toNat

def kernelShared (k : ℕ) : ℕ :=
  let tab := CandidateRows.prepare (w := k+4) triple
  KernelCache.many stateCode (CandidateRows.closingEdges tab PackedAdj.step) accepted
    (k+2) (seeds (k+4))

theorem exact_kernelShared (k : ℕ) : OMA.S_oeis_a146126.a (k+4) = kernelShared k := by
  rw [exact_shared, shared, kernelShared, Memo.many_correct, KernelCache.many_correct]
  congr 1
  apply List.map_congr_left
  intro s _
  exact (CandidateRows.closing_paths PackedAdj.step triple PackedAdj.finish s (k+2)).symm

end HardinRowBoundary.PackedCount
end

section
/-! ## KernelFiveVerified -/
open HardinRowBoundary.PackedCount

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
theorem hardin_width_five : OMA.S_oeis_a146126.a 5 = 235 :=
  (exact_kernelShared 1).trans (by decide +kernel)
end

section
/-! ## Meet -/
namespace HardinRowBoundary.Meet

/-- Validate a strip while allowing a real neighbour at either cut edge. -/
def strip {w} (above : Option (Row w)) : List (Row w) → Option (Row w) → Prop
  | [], _ => True
  | r::rs, below => valid above r (rs.head?.or below) ∧ strip (some r) rs below

private theorem flip_valid {w} (a b : Option (Row w)) (r : Row w) :
    valid a r b ↔ valid b r a := by
  unfold valid
  apply forall_congr'
  intro i
  tauto

theorem strip_append {w} (a b : Option (Row w)) (xs ys : List (Row w)) :
    strip a (xs++ys) b ↔ strip a xs (ys.head?.or b) ∧ strip (xs.getLast?.or a) ys b := by
  induction xs generalizing a with
  | nil => simp [strip]
  | cons x xs ih =>
    simp only [List.cons_append, strip, List.head?_append, ih (some x), and_assoc]
    cases xs with
    | nil => simp [strip]
    | cons y ys => simp [List.getLast?_cons]

theorem strip_reverse {w} (a b : Option (Row w)) (xs : List (Row w)) :
    strip a xs.reverse b ↔ strip b xs a := by
  induction xs generalizing a b with
  | nil => simp [strip]
  | cons x xs ih =>
    rw [List.reverse_cons,strip_append,ih]
    simp only [List.head?_cons, Option.some_or, List.getLast?_reverse,
      strip, List.head?_nil, Option.none_or, and_true]
    rw [flip_valid, and_comm]

theorem strip_completes {w} (a : Option (Row w)) (x : Row w) (xs : List (Row w)) :
    strip a (x::xs) none ↔ completes a x xs := by
  induction xs generalizing a x with
  | nil => simp [strip, completes]
  | cons y ys ih => simp only [strip, List.head?_cons, Option.some_or, completes] at ih ⊢; rw [ih]

theorem strip_ofFn {w k} (rows : Fin (k+1) → Row w) :
    strip none (List.ofFn rows) none ↔
      ∀ i, valid ((prev i).map rows) (rows i) ((nextRow i).map rows) := by
  rw [List.ofFn_succ,strip_completes]
  exact (indexed_iff_completes rows).symm

/-- Both half-strips are scanned from the outside of the board toward the cut. -/
theorem strip_meet {w} (left right : List (Row w)) :
    strip none (left ++ right.reverse) none ↔
    strip none left right.getLast? ∧ strip none right left.getLast? := by
  rw [strip_append,strip_reverse]
  simp

/-- Deterministic boundary state after scanning a prefix. Each step checks the
previous row, so only the final row can still have unsatisfied neighbours. -/
def scan {w} (s : AdjMachine.State w) : List (Row w) → Option (AdjMachine.State w)
  | [] => some s
  | r::rs => (AdjMachine.step s r).bind fun t => scan t rs

def endFits {w} (last mask : Row w) (below : Option (Row w)) : Bool :=
  match below with
  | none => AdjMachine.clear mask
  | some r => AdjMachine.fills last mask r

private theorem terminal {w} (a b : Option (Row w)) (x : Row w) :
    endFits x (AdjMachine.needMask a x) b = true ↔ valid a x b := by
  cases b with
  | none => exact AdjMachine.clear_spec _ _
  | some y => exact AdjMachine.fills_spec _ _ _

private theorem scan_spec {w} (a b : Option (Row w)) (x : Row w) (xs : List (Row w)) :
    strip a (x::xs) b ↔ ∃ r m, scan (some (x,AdjMachine.needMask a x)) xs = some (some (r,m)) ∧
      (x::xs).getLast? = some r ∧ endFits r m b = true := by
  induction xs generalizing a x with
  | nil => simp [strip, scan, terminal]
  | cons y ys ih =>
    by_cases hf : AdjMachine.fills x (AdjMachine.needMask a x) y = true
    · rw [show strip a (x::y::ys) b ↔ strip (some x) (y::ys) b by
            simp [strip,(AdjMachine.fills_spec a x y).1 hf]]
      simpa [scan, AdjMachine.step, hf] using ih (some x) y
    · have hn := mt (AdjMachine.fills_spec a x y).2 hf
      simp [strip, scan, AdjMachine.step, hf, hn]

theorem boundary_spec {w} (x : Row w) (xs : List (Row w)) (b : Option (Row w)) :
    strip none (x::xs) b ↔ ∃ r m, scan none (x::xs) = some (some (r,m)) ∧
      (x::xs).getLast? = some r ∧ endFits r m b = true :=
  scan_spec none b x xs

def compatible {w} : Option (AdjMachine.State w) → Option (AdjMachine.State w) → Bool
  | some (some (r,m)), some (some (t,n)) => AdjMachine.fills r m t && AdjMachine.fills t n r
  | _, _ => false

private theorem scan_last {w} (a : Option (Row w)) (x : Row w) (xs : List (Row w))
    {r m : Row w} (h : scan (some (x,AdjMachine.needMask a x)) xs = some (some (r,m))) :
    (x::xs).getLast? = some r := by
  induction xs generalizing a x with
  | nil => simp [scan] at h; simp [h.1]
  | cons y ys ih =>
    cases hf : AdjMachine.fills x (AdjMachine.needMask a x) y <;>
      simp [scan, AdjMachine.step,hf] at h
    simpa using ih (some x) y h

theorem adjacency_join {w} (x y : Row w) (xs ys : List (Row w)) :
    strip none ((x::xs) ++ (y::ys).reverse) none ↔
      compatible (scan none (x::xs)) (scan none (y::ys)) = true := by
  rw [strip_meet,boundary_spec,boundary_spec]
  constructor
  · rintro ⟨⟨r,m,ha,he,hf⟩,⟨t,n,hb,he',hf'⟩⟩
    rw [he'] at hf
    rw [he] at hf'
    simp only [ha,hb,compatible,Bool.and_eq_true]
    exact ⟨hf,hf'⟩
  · intro h
    generalize ha : scan none (x::xs) = left at h
    generalize hb : scan none (y::ys) = right at h
    rcases left with _ | _ | ⟨r,m⟩ <;> rcases right with _ | _ | ⟨t,n⟩ <;>
      simp [compatible] at h
    have he := scan_last none x xs ha
    have he' := scan_last none y ys hb
    exact ⟨⟨r,m,rfl,he,by simpa [he',endFits] using h.1⟩,
      ⟨t,n,rfl,he',by simpa [he,endFits] using h.2⟩⟩


/-- A half consists of the two rows at the outer board edge followed by its
interior rows, listed inward. Only the totals and final pending mask affect a join. -/
structure Summary (w : ℕ) where
  boundary : Option (AdjMachine.State w)
  first : Transfer.Signature
  second : Transfer.Signature
  interior : Transfer.Signature
  deriving DecidableEq

def summarize {w} (a b : Row w) (inside : List (Row w)) : Summary w :=
  ⟨scan none (a::b::inside), Transfer.signature a, Transfer.signature b,
    Transfer.bill Transfer.signature inside⟩

def joined {w} (l r : Summary w) : Bool :=
  compatible l.boundary r.boundary &&
    decide (l.first = r.second ∧ l.second = r.first ∧
      ∀ c, l.first c + l.second c + l.interior c + r.interior c = 5)

private theorem weight_join {k} (rows : Fin (k+4) → Row (k+4))
    (a b y x : Row (k+4)) (l r : List (Row (k+4))) (hlen : l.length+r.length = k)
    (hw : List.ofFn rows = (a::b::l) ++ (y::x::r).reverse) :
    signatureBudgets rows ↔ Transfer.signature a = Transfer.signature x ∧
      Transfer.signature b = Transfer.signature y ∧ ∀ c : Fin 3,
      Transfer.signature a c + Transfer.signature b c +
        Transfer.bill Transfer.signature l c + Transfer.bill Transfer.signature r c = 5 := by
  have he : List.ofFn rows = (a::b::(l++r.reverse)) ++ [x,y] := by
    simpa [List.reverse_cons,List.append_assoc] using hw
  rw [signatureBudgets_split rows a b x y (l++r.reverse) (by simpa using hlen) he]
  simp only [weights, List.map_cons, List.map_append, List.map_reverse, List.sum_cons,
    List.sum_append, List.sum_reverse, Transfer.signature, Transfer.bill]
  constructor
  · intro h
    refine ⟨funext (fun c => (h c (by have := c.isLt; omega)).2.1),
      funext (fun c => (h c (by have := c.isLt; omega)).2.2),?_⟩
    intro c
    have h' := (h c (by have := c.isLt; omega)).1
    omega
  · rintro ⟨h₁,h₂,hh⟩ c hc
    let i : Fin 3 := ⟨c,by omega⟩
    have he := hh i
    exact ⟨by simpa [Nat.add_assoc,i] using he,congrFun h₁ i,congrFun h₂ i⟩

/-- Pointwise join criterion for the very same predicate used to count the
catalogue sequence, valid for every cut leaving two boundary rows on each side. -/
theorem registered_join {k} (rows : Fin (k+4) → Row (k+4))
    (a b y x : Row (k+4)) (l r : List (Row (k+4))) (hlen : l.length+r.length = k)
    (hw : List.ofFn rows = (a::b::l) ++ (y::x::r).reverse) :
    ((∀ i, valid ((prev i).map rows) (rows i) ((nextRow i).map rows)) ∧
      signatureBudgets rows) ↔ joined (summarize a b l) (summarize y x r) = true := by
  rw [← strip_ofFn, weight_join rows a b y x l r hlen hw,hw,adjacency_join]
  simp only [joined,summarize, Bool.and_eq_true]
  apply and_congr_right
  intro _
  exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩

/-- Grouping by any finite set of occurring summaries preserves multiplicities. -/
theorem group_sum {A P : Type} [Fintype A] [DecidableEq P] (f : A → P) (g : P → ℕ) :
    (∑ a, g (f a)) =
      ∑ p ∈ Finset.univ.image f, (Finset.univ.filter fun a => f a = p).card * g p := by
  calc
    _ = ∑ p ∈ Finset.univ.image f, ∑ a ∈ Finset.univ.filter (fun a => f a = p), g (f a) :=
      (Finset.sum_fiberwise_of_maps_to (fun a _ => Finset.mem_image_of_mem f (Finset.mem_univ a)) _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      calc
        _ = ∑ _a ∈ Finset.univ.filter (fun a => f a=p), g p :=
          Finset.sum_congr rfl (fun a ha => congrArg g (Finset.mem_filter.mp ha).2)
        _ = _ := by simp

/-- Each compatible pair of summaries contributes the product of its two counts. -/
theorem product_count {A B P Q : Type} [Fintype A] [Fintype B] [DecidableEq P] [DecidableEq Q]
    (l : A → P) (r : B → Q) (join : P → Q → Bool) :
    (∑ a, ∑ b, if join (l a) (r b) then 1 else 0) =
    ∑ x ∈ Finset.univ.image l, ∑ y ∈ Finset.univ.image r,
      if join x y then
        (Finset.univ.filter fun a => l a = x).card * (Finset.univ.filter fun b => r b = y).card
      else 0 := by
  rw [group_sum l (fun x => ∑ b, if join x (r b) then 1 else 0)]
  apply Finset.sum_congr rfl
  intro x _
  rw [group_sum r (fun y => if join x y then 1 else 0), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  cases join x y <;> simp


private def reverseFn {A : Type} {n : ℕ} : (Fin n → A) ≃ (Fin n → A) where
  toFun f i := f i.rev
  invFun f i := f i.rev
  left_inv f := by funext i; simp
  right_inv f := by funext i; simp

private theorem reverseFn_list {A : Type} {n} (f : Fin n → A) :
    List.ofFn (reverseFn f) = (List.ofFn f).reverse := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [reverseFn,Fin.rev, Nat.sub_sub, Nat.add_comm 1 i]

private def castFn {A : Type} {m n : ℕ} (h : m=n) : (Fin m → A) ≃ (Fin n → A) :=
  h ▸ Equiv.refl _

private theorem castFn_list {A : Type} {m n} (h : m=n) (f : Fin m → A) :
    List.ofFn (castFn h f) = List.ofFn f := by subst n; rfl

abbrev Half (w m : ℕ) := Fin (m+2) → Row w

private def boardEquiv (l r : ℕ) :
    (Half (l+r+4) l × Half (l+r+4) r) ≃ (Fin (l+r+4) → Row (l+r+4)) :=
  (Equiv.prodCongr (Equiv.refl _) reverseFn).trans
    ((Fin.appendEquiv (l+2) (r+2)).trans (castFn (by omega)))

private theorem boardEquiv_list {l r : ℕ} (a : Half (l+r+4) l) (b : Half (l+r+4) r) :
    List.ofFn (boardEquiv l r (a,b)) = List.ofFn a ++ (List.ofFn b).reverse := by
  change List.ofFn (castFn _ (Fin.append a (reverseFn b))) = _
  rw [castFn_list, List.ofFn_fin_append, reverseFn_list]

private def inner {w n} (a : Half w n) := List.ofFn fun i : Fin n => a i.succ.succ

private theorem half_list {w n} (a : Half w n) :
    List.ofFn a = a 0 :: a 1 :: inner a := by rw [List.ofFn_succ, List.ofFn_succ]; rfl

def summary {w n} (a : Half w n) : Summary w := summarize (a 0) (a 1) (inner a)

private theorem board_join {l r : ℕ} (a : Half (l+r+4) l) (b : Half (l+r+4) r) :
    let rows := boardEquiv l r (a,b)
    (signatureBudgets rows ∧ ∀ i, valid ((prev i).map rows) (rows i) ((nextRow i).map rows)) ↔
      joined (summary a) (summary b) = true := by
  dsimp only
  rw [and_comm]
  apply registered_join
  · simp [inner]
  · rw [boardEquiv_list, half_list a, half_list b]

/-- Exact catalogue cardinality from the two half-summary histograms. Only
summaries that occur appear in the support, and each admissible pair contributes
the product of its independent multiplicities. -/
theorem exact_count (l r : ℕ) [DecidableEq (Summary (l+r+4))] :
    OMA.S_oeis_a146126.a (l+r+4) =
      ∑ x ∈ Finset.univ.image (@summary (l+r+4) l),
        ∑ y ∈ Finset.univ.image (@summary (l+r+4) r),
          if joined x y then
            (Finset.univ.filter (fun a : Half (l+r+4) l => summary a=x)).card *
              (Finset.univ.filter (fun b : Half (l+r+4) r => summary b=y)).card
          else 0 := by
  rw [← product_count (@summary (l+r+4) l) (@summary (l+r+4) r) joined]
  classical
  rw [registered_signature_count (by omega), Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter, ← (boardEquiv l r).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  exact if_congr (board_join a b) rfl rfl


private theorem scan_append {w} (state : AdjMachine.State w) (a b : List (Row w)) :
    scan state (a++b) = (scan state a).bind (fun u => scan u b) := by
  induction a generalizing state with
  | nil => rfl
  | cons x xs ih =>
    cases he : AdjMachine.step state x <;> simp [scan,he,ih]

def extend {w} (s : Summary w) (r : Row w) : Summary w :=
  {s with boundary := s.boundary.bind (fun u => AdjMachine.step u r),
          interior := fun c => s.interior c + Transfer.signature r c}

/-- All prefixes giving the same summary have the same successor summary for
every next row. This is the invariant for layer-by-layer half histograms. -/
theorem summarize_snoc {w} (a b x : Row w) (inside : List (Row w)) :
    summarize a b (inside++[x]) = extend (summarize a b inside) x := by
  have hscan : scan none ((a::b::inside)++[x]) =
      (scan none (a::b::inside)).bind (fun u => AdjMachine.step u x) := by
    rw [scan_append]
    cases ha : scan none (a::b::inside) with
    | none => rfl
    | some u => simp [scan]
  unfold summarize extend
  congr 1
  funext c
  simp [Transfer.bill]

def viable {w} (s : Summary w) : Bool :=
  s.boundary.join.isSome && decide (∀ c, s.first c + s.second c + s.interior c ≤ 5)

theorem joined_viable {w} (l r : Summary w) (h : joined l r = true) :
    viable l = true ∧ viable r = true := by
  unfold joined at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hb,hv⟩ := h
  obtain ⟨h₁,h₂,hc⟩ := of_decide_eq_true hv
  have stateOK : l.boundary.join.isSome = true ∧ r.boundary.join.isSome = true := by
    cases hl : l.boundary with
    | none => simp [hl,compatible] at hb
    | some u =>
      cases u with
      | none => simp [hl,compatible] at hb
      | some p =>
        cases hr : r.boundary with
        | none => simp [hl,hr,compatible] at hb
        | some v =>
          cases v with
          | none => simp [hl,hr,compatible] at hb
          | some q => simp
  have hL : ∀ c, l.first c + l.second c + l.interior c ≤ 5 := by
    intro c
    have := hc c
    omega
  have hR : ∀ c, r.first c + r.second c + r.interior c ≤ 5 := by
    intro c
    have := hc c
    rw [h₁,h₂] at this
    omega
  simp only [viable,Bool.and_eq_true]
  exact ⟨⟨stateOK.1,decide_eq_true hL⟩,⟨stateOK.2,decide_eq_true hR⟩⟩


def key {w} (s : Summary w) := (s.first,s.second,s.interior)

def complement {w} (s : Summary w) : Transfer.Signature × Transfer.Signature × Transfer.Signature :=
  (s.second,s.first,fun c => 5 - (s.first c + s.second c + s.interior c))

/-- A viable prefix can search just one signature bucket of the opposite
histogram. Only its two seam masks need to be checked within that bucket. -/
theorem joined_iff_complement {w} (l r : Summary w) :
    joined l r = true ↔ viable l = true ∧ key r = complement l ∧
      compatible l.boundary r.boundary = true := by
  constructor
  · intro h
    have hl := (joined_viable l r h).1
    unfold joined at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hb,hv⟩ := h
    obtain ⟨ha,he,hs⟩ := of_decide_eq_true hv
    refine ⟨hl,?_,hb⟩
    simp only [key,complement,Prod.mk.injEq]
    refine ⟨he.symm,ha.symm,funext (fun c => ?_)⟩
    have := hs c
    omega
  · rintro ⟨hl,hk,hb⟩
    unfold viable at hl
    simp only [Bool.and_eq_true] at hl
    have hcap := of_decide_eq_true hl.2
    simp only [key,complement,Prod.mk.injEq] at hk
    obtain ⟨h₁,h₂,hᵢ⟩ := hk
    simp only [joined,Bool.and_eq_true]
    refine ⟨hb,decide_eq_true ⟨h₂.symm,h₁.symm,fun c => ?_⟩⟩
    have hsum := congrFun hᵢ c
    have hbound := hcap c
    omega

end HardinRowBoundary.Meet
end

section
/-! ## Saturated -/
namespace HardinRowBoundary.Saturated

def blank (n : ℕ) : Row n := fun _ => false

@[simp] theorem weight_blank (n c : ℕ) : rowWeight (blank n) c = 0 := by simp [rowWeight,blank]

theorem blank_of_weights {n : ℕ} (hn : 4 ≤ n) (r : Row n)
    (h : ∀ c ≤ 2, rowWeight r c = 0) : r = blank n := by
  funext j
  change r j = false
  by_contra hne
  have hv : r j = true := by cases e : r j <;> simp_all
  let c := min 2 j.val
  have hc : c ≤ 2 := min_le_left _ _
  have hj : c ≤ j.val := min_le_right _ _
  have hj' : j.val < c+(n-2) := by dsimp [c]; have := j.isLt; omega
  have hs := h c hc
  unfold rowWeight at hs
  have he := Finset.card_eq_zero.mp hs
  have hm : j ∈ Finset.univ.filter (fun i : Fin n => c ≤ i.val ∧ i.val < c+(n-2) ∧ r i=true) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj,hj',hv⟩
  simp [he] at hm

theorem blank_valid {n} (hn : 2 ≤ n) (a b : Option (Row n)) : valid a (blank n) b := by
  intro j
  left
  by_cases hj : j.val=0
  · exact ⟨⟨1,by omega⟩,Or.inr (by dsimp; omega),rfl⟩
  · exact ⟨⟨j.val-1,by have := j.isLt; omega⟩,Or.inl (by dsimp; omega),rfl⟩

def occupiedOK {n} (r : Row n) : Prop := ∀ j, r j = true → horizontal r j

theorem between {n} (r : Row n) (a : Option (Row n))
    (ha : a = none ∨ a = some (blank n)) :
    valid a r (some (blank n)) ↔ occupiedOK r := by
  constructor
  · intro h j hj
    have he := h j
    rcases ha with rfl|rfl <;> simpa [agrees,blank,hj] using he
  · intro h j
    cases he : r j with
    | true => exact Or.inl (h j he)
    | false => exact Or.inr (Or.inr ⟨_,rfl,he.symm⟩)

private theorem blank_run {n} (hn : 2 ≤ n) (k : ℕ) (a x : Row n) :
    completes (some a) (blank n) (List.replicate k (blank n) ++ [x,blank n]) ↔ occupiedOK x := by
  induction k generalizing a with
  | zero => simp [completes,blank_valid hn,between x _ (Or.inr rfl)]
  | succ k ih => simp [List.replicate_succ,completes,blank_valid hn,ih]

theorem split_adjacency {n} (hn : 2 ≤ n) (k : ℕ) (a x : Row n) :
    completes none a (blank n :: (List.replicate k (blank n) ++ [x,blank n])) ↔
      occupiedOK a ∧ occupiedOK x := by
  simp only [completes,between a _ (Or.inl rfl),blank_run hn]

/-- A first row that consumes all three budgets forces every remaining row of
the top window to be empty; the lower two rows repeat the boundary signatures. -/
theorem forced {k : ℕ} (rows : Fin (k+4) → Row (k+4))
    (a b x y : Row (k+4)) (mid : List (Row (k+4))) (hm : mid.length=k)
    (hs : List.ofFn rows = (a::b::mid) ++ [x,y]) (ha : ∀ c ≤ 2, rowWeight a c=5) :
    signatureBudgets rows ↔ b = blank _ ∧ mid = List.replicate k (blank _) ∧
      (∀ c ≤ 2, rowWeight x c=5) ∧ y = blank _ := by
  rw [signatureBudgets_split rows a b x y mid hm hs]
  constructor
  · intro h
    have each (c : ℕ) (hc : c ≤ 2) : ∀ r ∈ b::mid, rowWeight r c = 0 := by
      have eq := (h c hc).1
      change rowWeight a c + ((b::mid).map (fun r => rowWeight r c)).sum = 5 at eq
      have hz : ((b::mid).map (fun r => rowWeight r c)).sum = 0 := by rw [ha c hc] at eq; omega
      intro r hr
      exact (List.sum_eq_zero_iff.mp hz) _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
    have hb := blank_of_weights (by omega) b (fun c hc => each c hc _ (by simp))
    refine ⟨hb,?_,fun c hc => ((h c hc).2.1).symm.trans (ha c hc),?_⟩
    · apply List.eq_replicate_iff.mpr
      exact ⟨hm,fun r hr => blank_of_weights (by omega) r (fun c hc => each c hc r (by simp [hr]))⟩
    · apply blank_of_weights (by omega)
      intro c hc
      simpa [hb] using (h c hc).2.2.symm
  · rintro ⟨rfl,rfl,hx,rfl⟩ c hc
    simp [weights,ha c hc,hx c hc]


def pattern {n} (k : ℕ) (a x : Row n) : List (Row n) :=
  (a::blank n::List.replicate k (blank n)) ++ [x,blank n]

def legal {n} (a : Row n) : Prop := (∀ c ≤ 2, rowWeight a c=5) ∧ occupiedOK a

def qualified {k : ℕ} (rows : Fin (k+4) → Row (k+4)) : Prop :=
  signatureBudgets rows ∧
  (∀ i, valid ((prev i).map rows) (rows i) ((nextRow i).map rows)) ∧
  (∀ c ≤ 2, rowWeight (rows 0) c=5)

theorem pattern_iff {k : ℕ} (rows : Fin (k+4) → Row (k+4)) :
    qualified rows ↔ ∃ a x, legal a ∧ legal x ∧ List.ofFn rows = pattern k a x := by
  constructor
  · rintro ⟨hbud,hadj,htop⟩
    obtain ⟨a,b,mid,x,y,hm,hs⟩ := exists_row_parts rows
    have h0 : rows 0 = a := by simpa [List.ofFn_succ] using congrArg List.head? hs
    rw [h0] at htop
    obtain ⟨rfl,rfl,hx,rfl⟩ := (forced rows a b x y mid hm hs htop).mp hbud
    have h := (AdjMachine.follows_ofFn rows).mpr hadj
    rw [hs] at h
    change Transfer.follows AdjMachine.step AdjMachine.finish none
      (a :: blank _ :: (List.replicate k (blank _) ++ [x,blank _])) = true at h
    rw [AdjMachine.follows_start,split_adjacency (by omega)] at h
    exact ⟨a,x,⟨htop,h.1⟩,⟨hx,h.2⟩,hs⟩
  · rintro ⟨a,x,⟨ha,hao⟩,⟨hx,hxo⟩,hs⟩
    have h0 : rows 0 = a := by simpa [List.ofFn_succ,pattern] using congrArg List.head? hs
    refine ⟨?_,?_,h0 ▸ ha⟩
    · exact (forced rows a _ x _ _ (List.length_replicate) hs ha).mpr ⟨rfl,rfl,hx,rfl⟩
    · apply (AdjMachine.follows_ofFn rows).mp
      rw [hs]
      change Transfer.follows AdjMachine.step AdjMachine.finish none
        (a :: blank _ :: (List.replicate k (blank _) ++ [x,blank _])) = true
      rw [AdjMachine.follows_start,split_adjacency (by omega)]
      exact ⟨hao,hxo⟩

def layout {n} (k : ℕ) (a x : Row n) (i : Fin (k+4)) : Row n :=
  (pattern k a x)[i.val]'(by simp [pattern]; omega)

theorem unfold_layout {n} (k : ℕ) (a x : Row n) :
    List.ofFn (layout k a x) = pattern k a x := by
  apply List.ext_getElem
  · simp [pattern]
  · intro i hi hj
    simp only [List.getElem_ofFn, layout]

theorem pattern_inj {n k} {a x b y : Row n} (h : pattern k a x = pattern k b y) :
    a=b ∧ x=y := by
  have ha := congrArg List.head? h
  have hx := congrArg (fun l => l.reverse.tail.head?) h
  exact ⟨by simpa [pattern] using ha, by simpa [pattern] using hx⟩

/-- If the first row uses all five available cells in each window, the only
choices left are two independent legal rows. -/
theorem square (k : ℕ) :
    Nat.card {rows : Fin (k+4) → Row (k+4) // qualified rows} =
      (Nat.card {r : Row (k+4) // legal r})^2 := by
  classical
  let Q := {r : Row (k+4) // legal r}
  let B := {rows : Fin (k+4) → Row (k+4) // qualified rows}
  let f : Q × Q → B := fun ⟨a,x⟩ => ⟨layout k a.val x.val,
    (pattern_iff _).mpr ⟨a.val,x.val,a.prop,x.prop,unfold_layout _ _ _⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨a,x⟩ ⟨b,y⟩ he
      have e := congrArg (fun q : B => List.ofFn q.val) he
      change List.ofFn (layout k a.val x.val) = List.ofFn (layout k b.val y.val) at e
      simp only [unfold_layout] at e
      obtain ⟨ha,hx⟩ := pattern_inj e
      exact Prod.ext (Subtype.ext ha) (Subtype.ext hx)
    · intro q
      obtain ⟨a,x,ha,hx,he⟩ := (pattern_iff q.val).mp q.prop
      refine ⟨(⟨a,ha⟩,⟨x,hx⟩),Subtype.ext ?_⟩
      apply List.ofFn_injective
      exact (unfold_layout k a x).trans he.symm
  exact (Nat.card_congr (Equiv.ofBijective f bij).symm).trans (by simp [Q,Nat.card_prod,pow_two])

end HardinRowBoundary.Saturated
end

section
/-! ## SaturatedEval -/
namespace HardinRowBoundary.Saturated
open PackedAdj

def supported {n} (r : BitVec n) : Bool := decide (r &&& lackHorizontal r = 0)

theorem supported_iff {n} (r : BitVec n) : supported r = true ↔ occupiedOK (decode r) := by
  simp only [supported,decide_eq_true_eq,BitVec.eq_of_getLsbD_eq_iff]
  constructor
  · intro h i hi
    apply (matches_spec r i).mp
    have hv := h i.val i.isLt
    change r.getLsbD i.val = true at hi
    cases hbit : (left r ||| right r).getLsbD i.val with
    | true => rfl
    | false => simp only [BitVec.getLsbD_and, lackHorizontal, BitVec.getLsbD_not,
        hi, hbit, BitVec.getLsbD_zero] at hv; simp [i.isLt] at hv
  · intro h j hj
    cases hr : r.getLsbD j with
    | false => simp [BitVec.getLsbD_and,hr]
    | true =>
      have hm := (matches_spec r ⟨j,hj⟩).mpr (h ⟨j,hj⟩ hr)
      change (left r ||| right r).getLsbD j = true at hm
      simp only [BitVec.getLsbD_and, lackHorizontal, BitVec.getLsbD_not, hr, hm,
        BitVec.getLsbD_zero]
      simp

def rowOK {n} (r : BitVec n) : Bool :=
  decide (PackedCount.triple r = ⟨5,5,5⟩) && supported r

theorem rowOK_iff {n} (r : BitVec n) : rowOK r = true ↔ legal (decode r) := by
  rw [rowOK,Bool.and_eq_true,decide_eq_true_eq,supported_iff]
  apply and_congr_left
  intro _
  constructor
  · intro he c hc
    have h := congrFun ((PackedCount.triple_value r).symm.trans (congrArg Transfer.Triple.value he))
      (⟨c,by omega⟩ : Fin 3)
    change rowWeight (decode r) c = (⟨5,5,5⟩ : Transfer.Triple).value ⟨c,by omega⟩ at h
    interval_cases c <;> exact h
  · intro h
    apply Transfer.Triple.value_inj.mp
    rw [PackedCount.triple_value]
    funext i
    fin_cases i <;> apply h <;> decide

def tally (n : ℕ) : ℕ := PackedSum.sum (w := n) fun r => if rowOK r then 1 else 0

theorem tally_card (n : ℕ) : tally n = Nat.card {r : Row n // legal r} := by
  let _ : Fintype (BitVec n) := Fintype.ofEquiv _ BitVec.equivFin.toEquiv.symm
  have he := (rowEquiv n).subtypeEquiv (fun r => rowOK_iff r)
  rw [← Nat.card_congr he,tally,PackedSum.sum_spec,Nat.card_eq_fintype_card,
      Fintype.card_subtype,Finset.card_filter]

theorem saturated_count (k : ℕ) : Nat.card {rows : Fin (k+4) → Row (k+4) // qualified rows}
    = (tally (k+4))^2 := (square k).trans (congrArg (fun t : ℕ => t^2) (tally_card _).symm)

end HardinRowBoundary.Saturated
end

section
/-! ## groups.SaturatedCounts -/
namespace HardinRowBoundary.Saturated
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem class_7 : Nat.card {rows : Fin 7 → Row 7 // qualified (k:=3) rows} = 1 :=
  (saturated_count 3).trans (congrArg (fun t : ℕ => t^2) (show tally 7 = 1 by decide +kernel))

theorem class_8 : Nat.card {rows : Fin 8 → Row 8 // qualified (k:=4) rows} = 16 :=
  (saturated_count 4).trans (congrArg (fun t : ℕ => t^2) (show tally 8 = 4 by decide +kernel))

theorem class_9 : Nat.card {rows : Fin 9 → Row 9 // qualified (k:=5) rows} = 64 :=
  (saturated_count 5).trans (congrArg (fun t : ℕ => t^2) (show tally 9 = 8 by decide +kernel))

theorem class_10 : Nat.card {rows : Fin 10 → Row 10 // qualified (k:=6) rows} = 196 :=
  (saturated_count 6).trans (congrArg (fun t : ℕ => t^2) (show tally 10 = 14 by decide +kernel))

theorem class_11 : Nat.card {rows : Fin 11 → Row 11 // qualified (k:=7) rows} = 484 :=
  (saturated_count 7).trans (congrArg (fun t : ℕ => t^2) (show tally 11 = 22 by decide +kernel))

theorem class_12 : Nat.card {rows : Fin 12 → Row 12 // qualified (k:=8) rows} = 1024 :=
  (saturated_count 8).trans (congrArg (fun t : ℕ => t^2) (show tally 12 = 32 by decide +kernel))
end HardinRowBoundary.Saturated
end

#print axioms HardinRowBoundary.PackedCount.exact_grouped

#print axioms hardin_width_five

#print axioms HardinRowBoundary.Meet.exact_count

#print axioms HardinRowBoundary.Saturated.square

#print axioms HardinRowBoundary.Saturated.class_7

#print axioms HardinRowBoundary.Saturated.class_8

#print axioms HardinRowBoundary.Saturated.class_9

#print axioms HardinRowBoundary.Saturated.class_10

#print axioms HardinRowBoundary.Saturated.class_11

#print axioms HardinRowBoundary.Saturated.class_12

import PairFilter
import PackedWindow
import EvalHistogram

namespace HardinHistogram
open Finset GridBoardCoefficient GridPacked
open private SquareWindows.window from OMAReductions.R_oeis_a146126_R1
open scoped Classical

/-- Any histogram of packed weights with these signed sums represents both the
single-placement contributions and the admissible ordered conflict corrections. -/
def Represents (n : ℕ) (hist : List GridEval.Term) : Prop :=
  ∀ f : ℕ → ℤ, (hist.map (fun t => t.2 * f t.1)).sum =
    2 * (∑ a ∈ HardinGrow.allGood n, f (pack (weight a))) -
      ∑ a ∈ HardinGrow.allGood n, ∑ b ∈ nearbyPartners a, f (pack (weight a + weight b))

noncomputable def value (n k : ℕ) : ℤ := coefficient n (unpack k) 0

noncomputable def scaled (n s i w : ℕ) : ℤ := by
  classical
  exact if GridEval.fits w s then (GridEval.digit w i : ℤ)*value n (s-w) else 0

theorem evalTermSum (n s i : ℕ) (hist : List GridEval.Term) :
    ((GridEval.termList hist s i).map (fun t => t.2 * value n t.1)).sum =
    (hist.map (fun t => t.2 * scaled n s i t.1)).sum := by
  induction hist with
  | nil => rfl
  | cons h ts ih =>
    rcases h with ⟨w,c⟩
    by_cases hf : GridEval.fits w s = true <;> by_cases hd : GridEval.digit w i = 0 <;>
      simp [GridEval.termList,scaled,hf,hd,GridEval.termList] at ih ⊢ <;> first | rw [ih]; ring | assumption

theorem weight_le {n} (a : Placement n) (i : GridBoardCoefficient.Axis) : weight a i ≤ a.card :=
  card_le_card inter_subset_left

theorem weight_nonzero {n} (hn : 13 ≤ n) (a : Placement n) (ha : a ∈ HardinGrow.allGood n) :
    weight a ≠ 0 := by
  obtain ⟨h1,_,h3⟩ := (HardinGrow.mem_allGood (by omega) _).mp ha
  obtain ⟨p,hp⟩ := h1.1
  obtain ⟨q,adj,_⟩ := h3 p
  obtain ⟨r,hr,t,ht,pr,_⟩ := SquareWindows.shared_window (by omega) adj
  intro hz
  have h := DFunLike.congr_fun hz ((⟨r,by omega⟩,⟨t,by omega⟩) : GridBoardCoefficient.Axis)
  change (a ∩ SquareWindows.window n r t).card = 0 at h
  exact (Nat.ne_of_gt (card_pos.mpr ⟨p,mem_inter.mpr ⟨hp,pr⟩⟩)) h

theorem value_zero {n} (hn : 13 ≤ n) : value n 0 = 1 := by
  have z : unpack 0 = 0 := by ext i; simp [unpack]
  simp only [value,z,coefficient,GridMarking.constant_card _ _ _ (weight_nonzero hn),Nat.cast_one]

theorem valid_bounds {k : ℕ} (h : GridEval.digitValid k = true) :
    k < 16^9 ∧ unpack k ≤ target := by
  simp [GridEval.digitValid] at h
  refine ⟨h.1,?_⟩
  intro i
  exact h.2 (finProdFinEquiv i).val (finProdFinEquiv i).isLt

theorem scaled_pack {n s} (hs : s ≤ target) (w : GridBoardCoefficient.Axis →₀ ℕ)
    (hw : ∀ i, w i ≤ 5) (j : Fin 9) :
    scaled n (pack s) j.val (pack w) = (w (coord j) : ℤ) * coefficient n s w := by
  classical
  have hs' (i) : s i ≤ 5 := hs i
  have hfit : GridEval.fits (pack w) (pack s) = true ↔ w ≤ s :=
    packed_fits (fun i => by have := hw i; omega) (fun i => by have := hs' i; omega)
  have hdigit : GridEval.digit (pack w) j.val = w (coord j) :=
    pack_digit (fun i => by have := hw i; omega) j
  unfold scaled
  by_cases hws : w ≤ s
  · rw [if_pos (hfit.mpr hws),hdigit,←pack_sub hws]
    have hb (i) : (s-w) i < 16 := by
      change s i-w i < 16
      have := hs' i
      omega
    simp only [value,unpack_pack hb,coefficient]
    congr 2
    rw [GridMarking.offset_card _ _ _ s w,if_pos hws]
  · rw [if_neg (fun h => hws (hfit.mp h))]
    simp only [coefficient,GridMarking.offset_card _ _ _ s w, if_neg hws,Nat.cast_zero,mul_zero]

theorem pairSum {n s} (hn : 13 ≤ n) (hs : s ≤ target)
    (a : Placement n) (ha : a ∈ HardinGrow.allGood n) (j : Fin 9) :
    (∑ b ∈ nearbyPartners a, scaled n (pack s) j.val (pack (weight a + weight b))) =
    ∑ b ∈ (HardinGrow.allGood n).filter (conflict a),
      ((weight a (coord j) + weight b (coord j) : ℕ) : ℤ) * coefficient n s (weight a + weight b) := by
  classical
  have sub : nearbyPartners a ⊆ (HardinGrow.allGood n).filter (conflict a) := by
    intro b hb
    obtain ⟨sm,ab,_⟩ := (mem_nearby _ _).mp hb
    exact mem_filter.mpr ⟨((mem_small (by omega) _).mp sm).1,ab⟩
  calc
    _ = ∑ b ∈ nearbyPartners a,
      ((weight a (coord j) + weight b (coord j) : ℕ) : ℤ) * coefficient n s (weight a + weight b) := by
      apply sum_congr rfl
      intro b hb
      have lim := ((mem_nearby _ _).mp hb).2.2
      exact scaled_pack hs _ (fun i => (Nat.add_le_add (weight_le a i) (weight_le b i)).trans lim) j
    _ = _ := by
      apply sum_subset sub
      intro b hb absent
      obtain ⟨hb,ab⟩ := mem_filter.mp hb
      have a2 := HardinGrow.two_le_of_good ((HardinGrow.mem_allGood (by omega) _).mp ha).1.1
        ((HardinGrow.good_iff (by omega) a).mp ((HardinGrow.mem_allGood (by omega) _).mp ha).2.2)
      have large : 5 < a.card+b.card := by
        by_contra! small
        exact absent ((mem_nearby _ _).mpr ⟨(mem_small (by omega) _).mpr ⟨hb,by omega⟩,ab,small⟩)
      rw [offset_zero_of_large_pair hn hs ha hb ab large]
      simp

/-- A checked packed histogram is sufficient for the verified evaluator to recover the
formal board count. The only numeric input is the histogram of actual component placements. -/
theorem satisfies_of_hist {n} (hn : 13 ≤ n) {hist : List GridEval.Term} (H : Represents n hist) :
    GridEval.satisfies (GridEval.histProblem hist) (value n) := by
  classical
  refine ⟨value_zero hn,?_⟩
  intro k i hval dpos
  change 0 < (if i<9 then 2*GridEval.digit k i else 0) at dpos
  have hil : i < 9 := by split at dpos <;> omega
  let j : Fin 9 := ⟨i,hil⟩
  obtain ⟨ub,hs⟩ := valid_bounds hval
  let s := unpack k
  have key : pack s = k := pack_unpack ub
  have pivot : GridEval.digit k i = s (coord j) := (unpack_coord k j).symm
  change (_ : ℤ) * value n k = ((GridEval.termList hist k i).map _).sum
  rw [evalTermSum,H]
  have hr := GridMarking.twice_recurrence (HardinGrow.allGood n) (@conflict n) (@conflictSymm n)
    (conflictRefl (show 2 ≤ n by omega)) (@weight n) s (noTriple hn hs) (coord j)
  change 2 * (s (coord j) * coefficient n s 0) +
    (∑ a ∈ HardinGrow.allGood n, ∑ b ∈ (HardinGrow.allGood n).filter (conflict a),
      (weight a (coord j)+weight b (coord j)) * coefficient n s (weight a + weight b)) =
      2 * ∑ a ∈ HardinGrow.allGood n, weight a (coord j) * coefficient n s (weight a) at hr
  have casted := congrArg (fun x : ℕ => (x : ℤ)) hr
  push_cast at casted
  have sing : (∑ a ∈ HardinGrow.allGood n, scaled n k i (pack (weight a))) =
    ∑ a ∈ HardinGrow.allGood n, (weight a (coord j) : ℤ) * coefficient n s (weight a) := by
    apply sum_congr rfl
    intro a ha
    rw [←key]
    exact scaled_pack hs _ (fun l => (weight_le a l).trans ((HardinGrow.mem_allGood (by omega) _).mp ha).2.1) j
  have pairs (a : Placement n) (ha : a ∈ HardinGrow.allGood n) := pairSum hn hs a ha j
  change ((if i<9 then 2*GridEval.digit k i else 0 : ℕ) : ℤ) * (coefficient n s 0 : ℤ) = _
  rw [if_pos hil,pivot,sing,←key,Finset.sum_congr rfl pairs]
  push_cast
  linear_combination casted

theorem target_value {n} (hn : 13 ≤ n) : value n 0x555555555 = (OMA.S_oeis_a146126.a n : ℤ) := by
  change (coefficient n (unpack _) 0 : ℤ) = _
  rw [←pack_target,unpack_pack (s := target) (by intro i; change 5 < 16; decide),count_eq_fiber hn]

#print axioms satisfies_of_hist
#print axioms target_value
end HardinHistogram

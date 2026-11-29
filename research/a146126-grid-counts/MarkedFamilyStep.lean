import OMAReductions.R_oeis_a146126_R1_H2_R1

/-!
# Nine-window grids and the recurrence for marked placements

R. H. Hardin introduced A146126, with conjectures by Václav Kotěšovec and
Colin Barker. @VashaTS registered the statement. This formalization by
@loredan1994 starts from @Mapika's component decomposition and their
nine-window counting argument (upstream PR 53393). The coefficient recurrence
below is proved by counting marked placements and correcting for a conflicting
partner. The six target numbers do not enter this proof.
-/

/-! Enumerating all bounded radius-two components for Mapika's Hardin board reduction. -/
open private SquareWindows.linked SquareWindows.Connected SquareWindows.cutConnected
  SquareWindows.goodNeighbours SquareWindows.connected_nonempty
  SquareWindows.Connected.one SquareWindows.Connected.add from OMAReductions.R_oeis_a146126_R1

open OMA.S_oeis_a146126 Finset
namespace HardinGrow
abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Placement (n : ℕ) := Finset (Cell n)

def axis {n : ℕ} (i : Fin n) : Finset (Fin n) :=
  (if h : 0 < i.val then {⟨i.val-1,by omega⟩} else ∅) ∪
  (if h : i.val+1 < n then {⟨i.val+1,h⟩} else ∅)

theorem mem_axis {n : ℕ} (i j : Fin n) :
    j ∈ axis i ↔ j.val+1=i.val ∨ i.val+1=j.val := by
  by_cases h : 0 < i.val <;> by_cases h' : i.val+1 < n <;>
    simp [axis,h,h',Fin.ext_iff] <;> omega

def neighbours {n} (p : Cell n) : Placement n :=
  ((axis p.1).image fun i => (i,p.2)) ∪ ((axis p.2).image fun j => (p.1,j))

theorem mem_neighbours {n} (p q : Cell n) : q ∈ neighbours p ↔ Adj p q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨i,j⟩
  simp [neighbours,mem_axis,Adj,Prod.mk.injEq]; tauto

def radiusTwo {n} (p : Cell n) : Placement n :=
  insert p (neighbours p ∪ (neighbours p).biUnion neighbours)

theorem mem_radiusTwo {n} (p q : Cell n) : q ∈ radiusTwo p ↔ SquareWindows.linked p q := by
  simp only [radiusTwo,mem_insert,mem_union,mem_biUnion,mem_neighbours,SquareWindows.linked]
  tauto

def grow {n} (S : Placement n) : Finset (Placement n) :=
  ((S.biUnion radiusTwo) \ S).image fun q => insert q S

theorem mem_grow {n} (S T : Placement n) :
    T ∈ grow S ↔ ∃ q, q ∉ S ∧ (∃ p ∈ S, SquareWindows.linked p q) ∧ insert q S = T := by
  simp only [grow,mem_image,mem_sdiff,mem_biUnion,mem_radiusTwo]
  grind

/-- Stage k contains the connected placements having k+1 cells. -/
def stage (n : ℕ) : ℕ → Finset (Placement n)
  | 0 => (univ : Placement n).image fun p => {p}
  | k+1 => (stage n k).biUnion grow

theorem mem_stage_sound {n k} {S : Placement n} (hs : S ∈ stage n k) :
    SquareWindows.Connected S ∧ S.card=k+1 := by
  induction k generalizing S with
  | zero =>
    obtain ⟨p,-,rfl⟩ := mem_image.mp hs
    exact ⟨SquareWindows.Connected.one p,card_singleton _⟩
  | succ k ih =>
    obtain ⟨T,hT,hg⟩ := mem_biUnion.mp hs
    obtain ⟨q,hq,linked,rfl⟩ := (mem_grow _ _).mp hg
    obtain ⟨ht,card⟩ := ih hT
    exact ⟨SquareWindows.Connected.add ht hq linked,by rw [card_insert_of_notMem hq,card]⟩

theorem mem_stage_complete {n} {S : Placement n} (h : SquareWindows.Connected S) :
    ∀ k, S.card=k+1 → S ∈ stage n k := by
  induction h with
  | one p =>
    intro k hk
    simp only [card_singleton] at hk
    obtain rfl : k=0 := by omega
    exact mem_image.mpr ⟨p,mem_univ _,rfl⟩
  | @add T q ht hq linked ih =>
    intro k hk
    rw [card_insert_of_notMem hq] at hk
    have ne := SquareWindows.connected_nonempty ht
    have pos := Finset.card_pos.mpr ne
    cases k with
    | zero => omega
    | succ k =>
      exact mem_biUnion.mpr ⟨T,ih k (by omega),(mem_grow _ _).mpr ⟨q,hq,linked,rfl⟩⟩

theorem mem_stage {n k} (S : Placement n) :
    S ∈ stage n k ↔ SquareWindows.Connected S ∧ S.card=k+1 :=
  ⟨mem_stage_sound,fun h => mem_stage_complete h.1 k h.2⟩
end HardinGrow

/-! Restrict the empty-cell neighbour test to the boundary of a placement. -/
open private SquareWindows.cutConnected SquareWindows.goodNeighbours from OMAReductions.R_oeis_a146126_R1
open OMA.S_oeis_a146126 Finset
namespace HardinGrow
def front {n} (S : Placement n) : Placement n := (S.biUnion neighbours) \ S

def goodLocal {n} (S : Placement n) : Prop :=
  (∀ p ∈ S, ∃ q ∈ neighbours p, q ∈ S) ∧
  (∀ p ∈ front S, ∃ q ∈ neighbours p, q ∉ S)

instance {n} (S : Placement n) : Decidable (goodLocal S) := by
  unfold goodLocal
  infer_instance

theorem adj_comm {n} (p q : Cell n) : Adj p q ↔ Adj q p := by
  simp only [Adj]
  grind

theorem has_neighbour {n} (hn : 2 ≤ n) (p : Cell n) : (neighbours p).Nonempty := by
  by_cases hi : p.1.val+1<n
  · refine ⟨(⟨p.1.val+1,hi⟩,p.2),(mem_neighbours _ _).mpr (Or.inr ⟨rfl,Or.inl rfl⟩)⟩
  · have hp := p.1.isLt
    exact ⟨(⟨p.1.val-1,by omega⟩,p.2),(mem_neighbours _ _).mpr (Or.inr ⟨rfl,Or.inr (by change p.1.val-1+1=p.1.val; omega)⟩)⟩

theorem good_iff {n} (hn : 2 ≤ n) (S : Placement n) : SquareWindows.goodNeighbours S ↔ goodLocal S := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro p hp
      obtain ⟨q,ha,hq⟩ := h p
      exact ⟨q,(mem_neighbours _ _).mpr ha,hq.mpr hp⟩
    · intro p hp
      obtain ⟨q,ha,hq⟩ := h p
      exact ⟨q,(mem_neighbours _ _).mpr ha,fun h => (mem_sdiff.mp hp).2 (hq.mp h)⟩
  · rintro ⟨hd,hl⟩ p
    by_cases hp : p ∈ S
    · obtain ⟨q,hq,hS⟩ := hd p hp
      exact ⟨q,(mem_neighbours _ _).mp hq,iff_of_true hS hp⟩
    · by_cases hb : p ∈ front S
      · obtain ⟨q,hq,hS⟩ := hl p hb
        exact ⟨q,(mem_neighbours _ _).mp hq,iff_of_false hS hp⟩
      · obtain ⟨q,hq⟩ := has_neighbour hn p
        have ha := (mem_neighbours _ _).mp hq
        have hq' : q ∉ S := fun h => hb (mem_sdiff.mpr ⟨mem_biUnion.mpr
          ⟨q,h,(mem_neighbours _ _).mpr ((adj_comm _ _).mp ha)⟩,hp⟩)
        exact ⟨q,ha,iff_of_false hq' hp⟩

theorem two_le_of_good {n} {S : Placement n} (non : S.Nonempty) (h : goodLocal S) : 2 ≤ S.card := by
  obtain ⟨p,hp⟩ := non
  obtain ⟨q,hq,hpq⟩ := h.1 p hp
  have ha := (mem_neighbours _ _).mp hq
  have ne : p ≠ q := by
    rintro rfl
    rcases ha with ⟨-,h|h⟩ | ⟨-,h|h⟩ <;> omega
  have sub : {p,q} ⊆ S := Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hpq)
  simpa [ne] using Finset.card_le_card sub

def allGood (n : ℕ) : Finset (Placement n) :=
  ((range 4).biUnion (fun k => stage n (k+1))).filter goodLocal

theorem mem_allGood {n} (hn : 2 ≤ n) (S : Placement n) : S ∈ allGood n ↔
    SquareWindows.cutConnected S ∧ S.card ≤ 5 ∧ SquareWindows.goodNeighbours S := by
  simp only [allGood,mem_filter,mem_biUnion,mem_range,mem_stage,←SquareWindows.connected_iff_cut, good_iff hn]
  constructor
  · rintro ⟨⟨k,hk,con,card⟩,hg⟩
    exact ⟨con,by omega,hg⟩
  · rintro ⟨con,card,hg⟩
    have ne := (SquareWindows.connected_iff_cut.mp con).1
    have two := two_le_of_good ne hg
    exact ⟨⟨S.card-2,by omega,con,by omega⟩,hg⟩
end HardinGrow

namespace GridMarking
open Finset
open scoped Classical
variable {α ι : Type*} [DecidableEq α]
abbrev Exponent (ι : Type*) := ι →₀ ℕ

def Independent (bad : α → α → Prop) (F : Finset α) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ¬ bad x y

def Fits (bad : α → α → Prop) (x : α) (F : Finset α) : Prop :=
  ∀ y ∈ F, ¬ bad x y

noncomputable def fiber (U : Finset α) (bad : α → α → Prop) (w : α → Exponent ι)
    (s d : Exponent ι) : Finset (Finset α) := by
  classical
  exact U.powerset.filter fun F => Independent bad F ∧ d + F.sum w = s

@[simp] theorem mem_fiber {U : Finset α} {bad : α → α → Prop} {w : α → Exponent ι}
    {s d : Exponent ι} {F : Finset α} :
    F ∈ fiber U bad w s d ↔ F ⊆ U ∧ Independent bad F ∧ d + F.sum w = s := by
  classical
  simp [fiber]

theorem marked_card (U : Finset α) (bad : α → α → Prop)
    (symm : ∀ {x y}, bad x y → bad y x) (refl : ∀ x ∈ U, bad x x)
    (w : α → Exponent ι) (s d : Exponent ι) {a : α} (ha : a ∈ U) :
    ((fiber U bad w s d).filter fun F => a ∈ F).card =
    ((fiber U bad w s (d+w a)).filter (fun F => Fits bad a F)).card := by
  classical
  refine card_bij' (fun F _ => F.erase a) (fun F _ => insert a F) ?_ ?_ ?_ ?_
  · intro F hF
    simp only [mem_filter,mem_fiber] at hF ⊢
    obtain ⟨⟨sub,ind,sum⟩,mem⟩ := hF
    refine ⟨⟨(erase_subset ..).trans sub, ?_, ?_⟩, ?_⟩
    · intro x hx y hy ne
      exact ind x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) ne
    · rw [add_assoc,add_sum_erase _ _ mem]
      exact sum
    · intro y hy
      exact ind a mem y (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm
  · intro F hF
    simp only [mem_filter,mem_fiber] at hF ⊢
    obtain ⟨⟨sub,ind,sum⟩,fits⟩ := hF
    have fresh : a ∉ F := fun h => fits a h (refl a ha)
    refine ⟨⟨insert_subset ha sub, ?_, ?_⟩, mem_insert_self ..⟩
    · intro x hx y hy ne
      simp only [mem_insert] at hx hy
      rcases hx with hx|hx <;> rcases hy with hy|hy
      · exact (ne (hx.trans hy.symm)).elim
      · subst x
        exact fits _ hy
      · subst y
        exact fun h => fits _ hx (symm h)
      · exact ind _ hx _ hy ne
    · rw [sum_insert fresh,←add_assoc]
      exact sum
  · intro F hF
    exact insert_erase (mem_filter.mp hF).2
  · intro F hF
    apply erase_insert
    exact fun h => (mem_filter.mp hF).2 a h (refl a ha)

end GridMarking

namespace GridMarking
open Finset
open scoped Classical
variable {α ι : Type*} [DecidableEq α]
variable {U : Finset α} {bad : α → α → Prop} {w : α → Exponent ι} {s : Exponent ι}

/-- Every chain of three mutually consecutive conflicting placements exceeds the budget. -/
def NoTriple (U : Finset α) (bad : α → α → Prop) (w : α → Exponent ι) (s : Exponent ι) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, bad a b → bad b c → ¬ w a + w b + w c ≤ s

theorem unique_hit (symm : ∀ {x y}, bad x y → bad y x) (ht : NoTriple U bad w s)
    {a : α} (ha : a ∈ U) {F : Finset α} (hF : F ∈ fiber U bad w s (w a)) :
    (F.filter (bad a)).card ≤ 1 := by
  classical
  obtain ⟨sub,_,sum⟩ := mem_fiber.mp hF
  apply card_le_one.mpr
  intro b hb c hc
  obtain ⟨bF,ab⟩ := mem_filter.mp hb
  obtain ⟨cF,ac⟩ := mem_filter.mp hc
  by_contra ne
  have psub : {b,c} ⊆ F := insert_subset bF (singleton_subset_iff.mpr cF)
  have bound := sum_le_sum_of_subset (f:=w) psub
  rw [sum_pair ne] at bound
  apply ht b (sub bF) a ha c (sub cF) (symm ab) ac
  rw [←sum,add_comm (w b) (w a),add_assoc]
  exact add_le_add_right bound _

theorem residual_fits (ht : NoTriple U bad w s) {a b : α} (ha : a ∈ U) (hb : b ∈ U)
    (ab : bad a b) {F : Finset α} (hF : F ∈ fiber U bad w s (w a+w b)) :
    Fits bad b F := by
  classical
  obtain ⟨sub,_,sum⟩ := mem_fiber.mp hF
  intro c hc bc
  apply ht a ha b hb c (sub hc) ab bc
  rw [←sum]
  exact add_le_add_right (single_le_sum (fun x _ => (show 0 ≤ w x from zero_le)) hc) _

/-- Count residual families that accept the mark, plus those with a unique conflict. -/
theorem marked_balance (symm : ∀ {x y}, bad x y → bad y x) (refl : ∀ x ∈ U, bad x x)
    (ht : NoTriple U bad w s) {a : α} (ha : a ∈ U) :
    ((fiber U bad w s 0).filter fun F => a ∈ F).card +
      (∑ b ∈ U.filter (bad a), (fiber U bad w s (w a+w b)).card) =
        (fiber U bad w s (w a)).card := by
  classical
  let T := fiber U bad w s (w a)
  let B := U.filter (bad a)
  have one (F : Finset α) (hF : F ∈ T) :
      (if Fits bad a F then 1 else 0) + (F.filter (bad a)).card = 1 := by
    have ub := unique_hit symm ht ha hF
    by_cases h : Fits bad a F
    · have z : F.filter (bad a) = ∅ := filter_eq_empty_iff.mpr h
      simp [h,z]
    · have pos : (F.filter (bad a)).Nonempty := by
        by_contra! he
        exact h (filter_eq_empty_iff.mp he)
      simp only [if_neg h,zero_add]
      exact le_antisymm ub (card_pos.mpr pos)
  have hits : ∑ F ∈ T, (F.filter (bad a)).card =
      ∑ b ∈ B, (T.filter fun F => b ∈ F).card := by
    refine Eq.trans ?_ (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (F : Finset α) (b : α) => b ∈ F) (s:=T) (t:=B))
    apply sum_congr rfl
    intro F hF
    congr 1
    ext b
    have sub := (mem_fiber.mp hF).1
    simp [B,Finset.bipartiteAbove]
    grind
  have point (b : α) (hb : b ∈ B) :
      (T.filter fun F => b ∈ F).card = (fiber U bad w s (w a+w b)).card := by
    obtain ⟨hbU,ab⟩ := mem_filter.mp hb
    rw [show (T.filter fun F => b ∈ F).card = _ from marked_card U bad symm refl w s (w a) hbU]
    exact congrArg card (filter_eq_self.mpr (fun F hF => residual_fits ht ha hbU ab hF))
  have mark := marked_card U bad symm refl w s 0 ha
  rw [zero_add] at mark
  rw [mark]
  change (T.filter (Fits bad a)).card + (∑ b ∈ B, _) = T.card
  rw [←sum_congr rfl point,←hits,card_filter,←sum_add_distrib]
  simpa using sum_congr rfl one

end GridMarking

namespace GridMarking
open Finset
open scoped Classical
variable {α ι : Type*} [DecidableEq α]

theorem marked_weight (U : Finset α) (bad : α → α → Prop) (w : α → Exponent ι)
    (s : Exponent ι) (i : ι) :
    (∑ a ∈ U, w a i * ((fiber U bad w s 0).filter fun F => a ∈ F).card) =
      s i * (fiber U bad w s 0).card := by
  classical
  let T := fiber U bad w s 0
  have item (a : α) :
      w a i * (T.filter fun F => a ∈ F).card = ∑ F ∈ T, if a ∈ F then w a i else 0 := by
    rw [card_filter,mul_sum]
    apply sum_congr rfl
    intro F hF
    split <;> simp_all
  have onF (F : Finset α) (hF : F ∈ T) :
      (∑ a ∈ U, if a ∈ F then w a i else 0) = s i := by
    obtain ⟨sub,_,eq⟩ := mem_fiber.mp hF
    have cut : U.filter (fun a => a ∈ F) = F := by ext x; exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨sub h,h⟩⟩
    rw [←sum_filter,cut]
    rw [zero_add] at eq
    simpa [Finsupp.finsetSum_apply] using DFunLike.congr_fun eq i
  change (∑ a ∈ U, w a i * (T.filter fun F => a ∈ F).card) = s i * T.card
  simp_rw [item]
  rw [sum_comm,sum_congr rfl onF]
  simp [Nat.mul_comm]

/-- The integer coefficient recurrence, written with natural additions on opposite sides. -/
theorem coefficient_recurrence (U : Finset α) (bad : α → α → Prop)
    (symm : ∀ {x y}, bad x y → bad y x) (refl : ∀ x ∈ U, bad x x)
    (w : α → Exponent ι) (s : Exponent ι) (ht : NoTriple U bad w s) (i : ι) :
    s i * (fiber U bad w s 0).card +
      (∑ a ∈ U, w a i * ∑ b ∈ U.filter (bad a), (fiber U bad w s (w a+w b)).card) =
      ∑ a ∈ U, w a i * (fiber U bad w s (w a)).card := by
  classical
  rw [←marked_weight U bad w s i,←sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  rw [←mul_add,marked_balance (bad:=bad) symm refl ht ha]

end GridMarking

namespace GridMarking
open Finset
open scoped Classical
variable {α ι : Type*} [DecidableEq α]

theorem offset_card (U : Finset α) (bad : α → α → Prop) (w : α → Exponent ι)
    (s d : Exponent ι) :
    (fiber U bad w s d).card = if d ≤ s then (fiber U bad w (s-d) 0).card else 0 := by
  classical
  split_ifs with h
  · congr 1
    ext F
    simp only [mem_fiber,zero_add]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    constructor
    · rintro rfl
      simp
    · intro e
      rw [e,add_comm,tsub_add_cancel_of_le h]
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro F hF
    obtain ⟨_,_,eq⟩ := mem_fiber.mp hF
    apply h
    rw [←eq]
    exact le_self_add

/-- The initial value when each allowed placement contributes a nonzero exponent. -/
theorem constant_card (U : Finset α) (bad : α → α → Prop) (w : α → Exponent ι)
    (pos : ∀ x ∈ U, w x ≠ 0) : (fiber U bad w 0 0).card = 1 := by
  classical
  have eq : fiber U bad w 0 0 = {∅} := by
    ext F
    simp only [mem_fiber,mem_singleton,zero_add]
    constructor
    · rintro ⟨sub,_,s⟩
      exact eq_empty_iff_forall_notMem.mpr fun x hx => pos x (sub hx)
        (le_antisymm (s ▸ single_le_sum (fun y _ => (show 0 ≤ w y from zero_le)) hx) zero_le)
    · rintro rfl
      simp [Independent]
  simp [eq]

end GridMarking

/- Coefficient form of @Mapika's placement-family bijection. The nine coordinates
are the nine admissible translates of the window. -/
open private SquareWindows.Point SquareWindows.window SquareWindows.cutConnected
  SquareWindows.goodNeighbours SquareWindows.separated SquareWindows.admissible
  from OMAReductions.R_oeis_a146126_R1
namespace GridBoardCoefficient
open Finset MvPolynomial
abbrev Axis := Fin 3 × Fin 3
abbrev Placement (n : ℕ) := Finset (Fin n × Fin n)
abbrev Family (n : ℕ) := Finset (Placement n)

noncomputable def weight {n : ℕ} (c : Placement n) : Axis →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (c ∩ SquareWindows.window n i.1 i.2).card

noncomputable def target : Axis →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 5

def allowed {n : ℕ} (c : Placement n) : Prop :=
  SquareWindows.cutConnected c ∧ c.card ≤ 5 ∧ SquareWindows.goodNeighbours c

noncomputable def families (n : ℕ) : Finset (Family n) := by
  classical
  exact univ.filter fun F => (∀ c ∈ F, allowed c) ∧ SquareWindows.separated F

noncomputable def polynomial (n : ℕ) : MvPolynomial Axis ℕ :=
  ∑ F ∈ families n, monomial (∑ c ∈ F, weight c) 1

theorem exactWeight {n : ℕ} (F : Family n) :
    (∑ c ∈ F, weight c) = target ↔
      ∀ r ≤ 2, ∀ t ≤ 2, (∑ c ∈ F, (c ∩ SquareWindows.window n r t).card) = 5 := by
  constructor
  · intro h r hr t ht
    have e := DFunLike.congr_fun h ((⟨r,by omega⟩,⟨t,by omega⟩) : Axis)
    simpa [weight,target,Finsupp.finsetSum_apply] using e
  · intro h
    ext i
    simpa [weight,target,Finsupp.finsetSum_apply] using h i.1 (by omega) i.2 (by omega)

/-- The desired number of arrays is one coefficient of the independence
polynomial of admissible component placements, weighted by their window counts. -/
theorem count_eq_coeff {n : ℕ} (hn : 13 ≤ n) :
    OMA.S_oeis_a146126.a n = coeff target (polynomial n) := by
  classical
  rw [SquareWindows.source_admissible_count hn, Nat.card_eq_fintype_card, Fintype.card_subtype,
    polynomial, coeff_sum]
  simp only [coeff_monomial, ← card_filter]
  congr 1
  apply Finset.ext
  intro F
  constructor
  · intro hf
    have h := (Finset.mem_filter.mp hf).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _,h.1,h.2.1⟩,
      (exactWeight F).mpr h.2.2⟩
  · intro hf
    have h := Finset.mem_filter.mp hf
    have h' := Finset.mem_filter.mp h.1
    exact Finset.mem_filter.mpr ⟨mem_univ _,h'.2.1,h'.2.2,(exactWeight F).mp h.2⟩

end GridBoardCoefficient

/- Extends @Mapika's six-point window argument to labelled occurrences.
Overlapping or repeated placements may use the same physical board cell. -/
open private SquareWindows.axis_set SquareWindows.window SquareWindows.Near
  SquareWindows.Connected SquareWindows.linked_sym SquareWindows.linked SquareWindows.linked_near from OMAReductions.R_oeis_a146126_R1

namespace GridWindowMultiplicity
open Finset
variable {α : Type*} [DecidableEq α] {n : ℕ}

abbrev Cell (n : ℕ) := Fin n × Fin n

inductive Grows (loc : α → Cell n) : Finset α → Prop
  | one (x : α) : Grows loc {x}
  | add {s : Finset α} {x : α} (prev : Grows loc s) (fresh : x ∉ s)
      (nearby : ∃ y ∈ s, SquareWindows.linked (loc y) (loc x)) : Grows loc (insert x s)

theorem spread {loc : α → Cell n} {s : Finset α} (h : Grows loc s) :
    ∀ x ∈ s, ∀ y ∈ s,
      (loc x).1.val ≤ (loc y).1.val + 2 * (s.card - 1) ∧
      (loc x).2.val ≤ (loc y).2.val + 2 * (s.card - 1) := by
  induction h with
  | one => simp
  | @add s z prev fresh nearby ih =>
    obtain ⟨u, hu, hlink⟩ := nearby
    obtain ⟨ha,hb,hc,hd⟩ := SquareWindows.linked_near hlink
    have hs : 0 < s.card := card_pos.mpr ⟨u,hu⟩
    rw [card_insert_of_notMem fresh]
    intro x hx y hy
    simp only [mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · omega
    · have := ih u hu y hy
      omega
    · have := ih x hx u hu
      omega
    · have := ih x hx y hy
      omega

/-- If six labelled occurrences form a connected cluster, one of the nine windows
contains all six, even when different labels refer to the same cell. -/
theorem sharedWindowOfSix (hn : 13 ≤ n) {loc : α → Cell n} {s : Finset α}
    (hg : Grows loc s) (hs : s.card = 6) :
    ∃ r ≤ 2, ∃ t ≤ 2, ∀ x ∈ s, loc x ∈ SquareWindows.window n r t := by
  have ne : s.Nonempty := card_pos.mp (by omega)
  have bounds : ∀ p ∈ s.image loc, ∀ q ∈ s.image loc,
      p.1.val ≤ q.1.val + 10 ∧ p.2.val ≤ q.2.val + 10 := by
    intro p hp q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    simpa [hs] using spread hg x hx y hy
  obtain ⟨r,hr,hrow⟩ := SquareWindows.axis_set hn (s.image loc) (ne.image _) Prod.fst
    (fun p hp q hq => (bounds p hp q hq).1)
  obtain ⟨t,ht,hcol⟩ := SquareWindows.axis_set hn (s.image loc) (ne.image _) Prod.snd
    (fun p hp q hq => (bounds p hp q hq).2)
  refine ⟨r,hr,t,ht,?_⟩
  intro x hx
  have hp := mem_image_of_mem loc hx
  exact mem_filter.mpr ⟨mem_univ _,(hrow _ hp).1,(hrow _ hp).2,hcol _ hp⟩

/-- Under the nine window capacities every connected cluster has at most five
labelled occurrences. This is the support bound needed in the cluster expansion. -/
theorem clusterSize (hn : 13 ≤ n) (loc : α → Cell n) (u : Finset α)
    (cap : ∀ r ≤ 2, ∀ t ≤ 2, (u.filter fun x => loc x ∈ SquareWindows.window n r t).card ≤ 5)
    {s : Finset α} (hg : Grows loc s) : s ⊆ u → s.card ≤ 5 := by
  induction hg with
  | one => simp
  | @add s x prev fresh nearby ih =>
    intro sub
    have hprev := ih (fun y hy => sub (mem_insert_of_mem hy))
    by_contra! hlarge
    have hs : (insert x s).card = 6 := by rw [card_insert_of_notMem fresh] at *; omega
    obtain ⟨r,hr,t,ht,hw⟩ := sharedWindowOfSix hn (.add prev fresh nearby) hs
    have subw : insert x s ⊆ u.filter (fun y => loc y ∈ SquareWindows.window n r t) :=
      fun y hy => mem_filter.mpr ⟨sub hy,hw y hy⟩
    have := (card_le_card subw).trans (cap r hr t ht)
    omega

/-- Every nonempty set whose only nonempty closed subset is itself admits a growth order. -/
theorem growsOfClosure {loc : α → Cell n} {s : Finset α} (hs : s.Nonempty)
    (whole : ∀ t ⊆ s, t.Nonempty →
      (∀ x ∈ t, ∀ y ∈ s, SquareWindows.linked (loc x) (loc y) → y ∈ t) → t = s) :
    Grows loc s := by
  classical
  obtain ⟨x,hx⟩ := hs
  let candidates := s.powerset.filter (Grows loc)
  have first : {x} ∈ candidates :=
    mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx), Grows.one x⟩
  obtain ⟨t,ht,maximal⟩ := exists_max_image candidates card ⟨_,first⟩
  have htg := (mem_filter.mp ht).2
  have hsub := mem_powerset.mp (mem_filter.mp ht).1
  have hn : t.Nonempty := card_pos.mp (by have := maximal _ first; simpa using this)
  suffices t = s by simpa only [← this] using htg
  apply whole t hsub hn
  intro u hu v hv hl
  by_contra missing
  have hext : insert v t ∈ candidates :=
    mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hv hsub), Grows.add htg missing ⟨u,hu,hl⟩⟩
  have := maximal _ hext
  rw [card_insert_of_notMem missing] at this
  omega

/-- A closed subset that contains any occurrence in a grown cluster contains all of it. -/
theorem absorb {loc : α → Cell n} {s t u : Finset α} (hg : Grows loc s)
    (closing : ∀ x ∈ t, ∀ y ∈ u, SquareWindows.linked (loc x) (loc y) → y ∈ t)
    (sub : s ⊆ u) {z : α} (hz : z ∈ s) (zt : z ∈ t) : s ⊆ t := by
  induction hg generalizing z with
  | one x =>
    have := mem_singleton.mp hz
    subst z
    exact singleton_subset_iff.mpr zt
  | @add s v prev fresh near ih =>
    obtain ⟨x,hx,hlink⟩ := near
    have sub' : s ⊆ u := fun y hy => sub (mem_insert_of_mem hy)
    have vu : v ∈ u := sub (mem_insert_self _ _)
    have old : s ⊆ t := by
      rcases mem_insert.mp hz with rfl | hm
      · exact ih sub' hx (closing _ zt _ (sub' hx) (SquareWindows.linked_sym hlink))
      · exact ih sub' hm zt
    exact insert_subset (closing _ (old hx) _ vu hlink) old

theorem growsUnion {loc : α → Cell n} {s t : Finset α} (hs : Grows loc s)
    (ht : Grows loc t) {x y : α} (hx : x ∈ s) (hy : y ∈ t)
    (hxy : SquareWindows.linked (loc x) (loc y)) : Grows loc (s ∪ t) := by
  apply growsOfClosure ⟨x, mem_union_left _ hx⟩
  intro v hv hne closed
  apply Subset.antisymm hv
  obtain ⟨z,hz⟩ := hne
  have hsu : s ⊆ s ∪ t := subset_union_left
  have htu : t ⊆ s ∪ t := subset_union_right
  rcases mem_union.mp (hv hz) with hzs | hzt
  · have sv := absorb hs closed hsu hzs hz
    have tv := absorb ht closed htu hy (closed _ (sv hx) _ (htu hy) hxy)
    exact union_subset sv tv
  · have tv := absorb ht closed htu hzt hz
    have sv := absorb hs closed hsu hx (closed _ (tv hy) _ (hsu hx) (SquareWindows.linked_sym hxy))
    exact union_subset sv tv

def label (i : ℕ) : Cell n ↪ ℕ × Cell n := ⟨fun p => (i,p), fun _ _ h => congrArg Prod.snd h⟩

theorem mem_label (i : ℕ) (s : Finset (Cell n)) (x : ℕ × Cell n) :
    x ∈ s.map (label i) ↔ x.1 = i ∧ x.2 ∈ s := by
  rcases x with ⟨j,p⟩
  constructor
  · intro h
    obtain ⟨u,hu,he⟩ := mem_map.mp h
    change (i,u) = (j,p) at he
    cases he
    exact ⟨rfl,hu⟩
  · rintro ⟨hj,hp⟩
    change j = i at hj
    subst j
    exact mem_map_of_mem (label i) hp

theorem labelledGrows (i : ℕ) {s : Finset (Cell n)} (h : SquareWindows.Connected s) :
    Grows Prod.snd (s.map (label i)) := by
  induction h with
  | one p => simpa using (Grows.one (loc := Prod.snd) (label i p))
  | @add s q h hq near ih =>
    obtain ⟨p,hp,link⟩ := near
    rw [map_insert]
    exact Grows.add ih (by simpa using hq) ⟨_,mem_map_of_mem _ hp,link⟩

theorem labelDisjoint (i j : ℕ) (h : i ≠ j) (s t : Finset (Cell n)) :
    Disjoint (s.map (label i)) (t.map (label j)) := by
  apply disjoint_left.mpr
  intro x hx hy
  exact h (((mem_label _ _ _).mp hx).1.symm.trans ((mem_label _ _ _).mp hy).1)

def taggedTriple (a b c : Finset (Cell n)) : Finset (ℕ × Cell n) :=
  a.map (label 0) ∪ b.map (label 1) ∪ c.map (label 2)

theorem tripleCard (a b c : Finset (Cell n)) :
    (taggedTriple a b c).card = a.card + b.card + c.card := by
  unfold taggedTriple
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨labelDisjoint _ _ (by decide) _ _,
    labelDisjoint _ _ (by decide) _ _⟩), card_union_of_disjoint (labelDisjoint _ _ (by decide) _ _)]
  simp

theorem filterTriple (a b c w : Finset (Cell n)) :
    (taggedTriple a b c).filter (fun x => x.2 ∈ w) = taggedTriple (a ∩ w) (b ∩ w) (c ∩ w) := by
  ext x
  simp only [taggedTriple, mem_filter, mem_union, mem_label, mem_inter]
  tauto

theorem linkedTripleTooLarge (hn : 13 ≤ n) {a b c : Finset (Cell n)}
    (ha : SquareWindows.Connected a) (hb : SquareWindows.Connected b) (hc : SquareWindows.Connected c)
    (hsize : 5 < a.card + b.card + c.card)
    (hab : ∃ p ∈ a, ∃ q ∈ b, SquareWindows.linked p q)
    (hbc : ∃ q ∈ b, ∃ v ∈ c, SquareWindows.linked q v) :
    ∃ r ≤ 2, ∃ t ≤ 2,
      5 < (a ∩ SquareWindows.window n r t).card + (b ∩ SquareWindows.window n r t).card +
        (c ∩ SquareWindows.window n r t).card := by
  classical
  obtain ⟨p,hp,q,hq,pq⟩ := hab
  obtain ⟨u,hu,v,hv,uv⟩ := hbc
  have ab := growsUnion (labelledGrows 0 ha) (labelledGrows 1 hb)
    (mem_map_of_mem _ hp) (mem_map_of_mem _ hq) (by exact pq)
  have allg : Grows Prod.snd (taggedTriple a b c) :=
    growsUnion ab (labelledGrows 2 hc) (mem_union_right _ (mem_map_of_mem _ hu))
      (mem_map_of_mem _ hv) (by exact uv)
  by_contra! cap
  have h := clusterSize hn Prod.snd (taggedTriple a b c)
    (fun r hr t ht => by rw [filterTriple, tripleCard]; exact cap r hr t ht) allg Subset.rfl
  rw [tripleCard] at h
  omega


end GridWindowMultiplicity

/- The exact placement family for Hardin's grids satisfies the hypotheses of
the finite coefficient recurrence. The proof counts repetitions in conflicts. -/
open private SquareWindows.linked SquareWindows.linked_sym SquareWindows.separated
  SquareWindows.admissible SquareWindows.cutConnected SquareWindows.window
  from OMAReductions.R_oeis_a146126_R1
namespace GridBoardCoefficient
open Finset
open scoped Classical

def conflict {n} (a b : Placement n) : Prop :=
  ∃ p ∈ a, ∃ q ∈ b, SquareWindows.linked p q

theorem conflictSymm {n} {a b : Placement n} (h : conflict a b) : conflict b a := by
  obtain ⟨p,hp,q,hq,link⟩ := h
  exact ⟨q,hq,p,hp,SquareWindows.linked_sym link⟩

theorem conflictRefl {n} (hn : 2 ≤ n) (a : Placement n) (ha : a ∈ HardinGrow.allGood n) :
    conflict a a := by
  obtain ⟨p,hp⟩ := ((HardinGrow.mem_allGood hn a).mp ha).1.1
  exact ⟨p,hp,p,hp,Or.inl rfl⟩

theorem noTriple {n} (hn : 13 ≤ n) {s : Axis →₀ ℕ} (hs : s ≤ target) :
    GridMarking.NoTriple (HardinGrow.allGood n) conflict weight s := by
  have hn' : 2 ≤ n := by omega
  intro a ha b hb c hc ab bc hle
  have part (x : Placement n) (h : x ∈ HardinGrow.allGood n) :
      SquareWindows.cutConnected x ∧ 2 ≤ x.card := by
    obtain ⟨h1,_,h3⟩ := (HardinGrow.mem_allGood hn' x).mp h
    exact ⟨h1,HardinGrow.two_le_of_good h1.1 ((HardinGrow.good_iff hn' x).mp h3)⟩
  obtain ⟨ca,na⟩ := part a ha
  obtain ⟨cb,nb⟩ := part b hb
  obtain ⟨cc,nc⟩ := part c hc
  obtain ⟨r,hr,t,ht,hex⟩ := GridWindowMultiplicity.linkedTripleTooLarge hn
    (SquareWindows.connected_iff_cut.mpr ca) (SquareWindows.connected_iff_cut.mpr cb)
    (SquareWindows.connected_iff_cut.mpr cc) (by omega) ab bc
  have h := (hle.trans hs) ((⟨r,by omega⟩,⟨t,by omega⟩) : Axis)
  change (a ∩ SquareWindows.window n r t).card + (b ∩ SquareWindows.window n r t).card +
    (c ∩ SquareWindows.window n r t).card ≤ 5 at h
  omega

theorem separated_iff {n} (F : Family n) :
    SquareWindows.separated F ↔ GridMarking.Independent conflict F := by
  constructor
  · intro h x hx y hy ne hxy
    obtain ⟨p,hp,q,hq,pq⟩ := hxy
    exact ne (h x hx y hy p hp q hq pq)
  · intro h x hx y hy p hp q hq link
    by_contra ne
    exact h x hx y hy ne ⟨p,hp,q,hq,link⟩

noncomputable def coefficient (n : ℕ) (s d : Axis →₀ ℕ) : ℕ :=
  (GridMarking.fiber (HardinGrow.allGood n) conflict weight s d).card

theorem count_eq_fiber {n} (hn : 13 ≤ n) : OMA.S_oeis_a146126.a n = coefficient n target 0 := by
  classical
  rw [SquareWindows.source_admissible_count hn, Nat.card_eq_fintype_card, Fintype.card_subtype, coefficient]
  congr 1
  apply Finset.ext
  intro F
  rw [GridMarking.mem_fiber, zero_add]
  constructor
  · intro h
    obtain ⟨ok,sep,w⟩ := (Finset.mem_filter.mp h).2
    exact ⟨fun c hc => (HardinGrow.mem_allGood (by omega) c).mpr (ok c hc),
      (separated_iff _).mp sep,(exactWeight F).mpr w⟩
  · rintro ⟨sub,ind,w⟩
    exact Finset.mem_filter.mpr ⟨mem_univ _,fun c hc => (HardinGrow.mem_allGood (by omega) c).mp
      (sub hc),(separated_iff F).mpr ind,(exactWeight F).mp w⟩

theorem gridRecurrence {n} (hn : 13 ≤ n) (s : Axis →₀ ℕ) (hs : s ≤ target) (i : Axis) :
    s i * coefficient n s 0 +
      (∑ a ∈ HardinGrow.allGood n, weight a i *
        ∑ b ∈ (HardinGrow.allGood n).filter (conflict a), coefficient n s (weight a + weight b)) =
    ∑ a ∈ HardinGrow.allGood n, weight a i * coefficient n s (weight a) :=
  GridMarking.coefficient_recurrence (HardinGrow.allGood n) (@conflict n) (@conflictSymm n)
    (conflictRefl (show 2 ≤ n by omega)) (@weight n) s (noTriple hn hs) i

end GridBoardCoefficient

namespace GridBoardCoefficient
open Finset
open private SquareWindows.window from OMAReductions.R_oeis_a146126_R1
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

end GridBoardCoefficient

open Finset GridBoardCoefficient

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_oeis_a146126_R1_H2_R1.H1 := by
  classical
  intro n hn _
  let U := (univ : Finset (Placement n)).filter allowed
  have eq : U = HardinGrow.allGood n := by
    apply Finset.ext
    intro a
    change (a ∈ (univ : Finset (Placement n)).filter allowed) ↔ _
    rw [mem_filter_univ,HardinGrow.mem_allGood (by omega)]
    rfl
  refine ⟨fun s => coefficient n s 0, count_eq_fiber hn, ?_, ?_⟩
  · exact GridMarking.constant_card _ _ _ (weight_nonzero hn)
  · intro s hs i
    let rem (d : Axis →₀ ℕ) := if d ≤ s then coefficient n (s-d) 0 else 0
    have step (d : Axis →₀ ℕ) : rem d = coefficient n s d :=
      (GridMarking.offset_card (HardinGrow.allGood n) (@conflict n) (@weight n) s d).symm
    have finalRec : s i * coefficient n s 0 +
      (∑ a ∈ U, weight a i * ∑ b ∈ U.filter (conflict a), rem (weight a+weight b)) =
      ∑ a ∈ U, weight a i * rem (weight a) := by
      simp only [eq,step]
      exact gridRecurrence hn s hs i
    dsimp only
    unfold U rem allowed conflict weight at finalRec
    convert! finalRec using 1 <;> congr! 8

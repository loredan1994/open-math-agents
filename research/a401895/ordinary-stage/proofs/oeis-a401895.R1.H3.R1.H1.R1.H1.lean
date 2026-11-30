import OMAReductions.R_oeis_a401895_R1_H3_R1_H1_R1
import Mathlib

/-! The conjecture is due to Tomas Laris. The two-ended tests and 18-digit seeds come
from @yantisj2 (#116127). The first-departure arithmetic and its partition into
six and eight heads are due to @intellicoins1 (#151069), and build on work by
@physbuzz and @con123-gif. Credit: @loredan1994 for the fourth-block sieve and
the new length threshold. -/

namespace SixesCarry
open Finset

/-- First coordinates of pairs from A × B whose sum is u. -/
def fiber (A B : Finset ℕ) (u : ℕ) : Finset ℕ :=
  A.filter fun x => x ≤ u ∧ u - x ∈ B

theorem tail_fiber_bound (A B : Finset ℕ) (r j : ℕ)
    (bounded : ∀ a ∈ A, a < r)
    (unique : ∀ k ≤ r, (fiber A B k).card ≤ 1) :
    ((fiber A B (r+j)).card).choose 2 ≤
      (r-1) + (fiber A B (r+j)).card * (j-1) := by
  let t := r+j
  let S := fiber A B t
  let T := (S ×ˢ S).filter (fun p => p.1 < p.2)
  let large := T.filter fun p => j ≤ p.2-p.1
  let small := T.filter fun p => ¬j ≤ p.2-p.1
  have memS (a : ℕ) (h : a∈S) : a∈A ∧ a≤t ∧ t-a∈B :=
    mem_filter.mp h
  have memT (p : ℕ × ℕ) (h : p∈T) : p.1∈S ∧ p.2∈S ∧ p.1<p.2 := by
    obtain ⟨m,l⟩ := mem_filter.mp h
    exact ⟨(mem_product.mp m).1,(mem_product.mp m).2,l⟩
  have bigBound : large.card ≤ (Finset.Icc 1 (r-1)).card := by
    apply card_le_card_of_injOn (fun p => p.2-p.1)
    · intro p hp
      obtain ⟨pT,_⟩ := mem_filter.mp hp
      obtain ⟨_,yS,lt⟩ := memT _ pT
      have := bounded _ (memS _ yS).1
      change p.2-p.1 ∈ Finset.Icc 1 (r-1)
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · rintro ⟨x,y⟩ hp ⟨z,w⟩ hq he
      obtain ⟨pT,pj⟩ := mem_filter.mp hp
      obtain ⟨qT,_⟩ := mem_filter.mp hq
      obtain ⟨hx,hy,hxy⟩ := memT _ pT
      obtain ⟨hz,hw,hzw⟩ := memT _ qT
      obtain ⟨xA,xt,_⟩ := memS _ hx
      obtain ⟨_,yt,yB⟩ := memS _ hy
      obtain ⟨zA,zt,_⟩ := memS _ hz
      obtain ⟨_,wt,wB⟩ := memS _ hw
      change y - x = w - z at he
      change j ≤ y - x at pj
      change x < y at hxy
      change z < w at hzw
      let k := x+(t-y)
      have kr : k ≤ r := by dsimp [k,t] at *; omega
      have core := Finset.card_le_one.mp (unique _ kr)
      have xm : x ∈ fiber A B k := by
        apply mem_filter.mpr
        refine ⟨xA,by dsimp [k]; omega,?_⟩
        simpa [k] using yB
      have zm : z ∈ fiber A B k := by
        apply mem_filter.mpr
        refine ⟨zA,by dsimp [k]; omega,?_⟩
        rwa [show k-z=t-w by dsimp [k]; omega]
      have xz := core _ xm _ zm
      exact Prod.ext xz (by dsimp; omega)
  have tinyBound : small.card ≤ (S ×ˢ range (j-1)).card := by
    apply card_le_card_of_injOn (fun p => (p.1,p.2-p.1-1))
    · intro p hp
      obtain ⟨pT,pj⟩ := mem_filter.mp hp
      obtain ⟨xS,_,lt⟩ := memT _ pT
      change ¬ j ≤ p.2-p.1 at pj
      change (p.1,p.2-p.1-1) ∈ _
      exact mem_product.mpr ⟨xS,mem_range.mpr (show p.2-p.1-1 < j-1 by omega)⟩
    · rintro ⟨x,y⟩ hp ⟨z,w⟩ hq he
      have hxy : x<y := (memT _ (mem_filter.mp hp).1).2.2
      have hzw : z<w := (memT _ (mem_filter.mp hq).1).2.2
      change (x,y-x-1)=(z,w-z-1) at he
      simp only [Prod.mk.injEq] at he
      exact Prod.ext he.1 (by dsimp; omega)
  have parts : large.card + small.card = T.card := card_filter_add_card_filter_not ..
  have cc : T.card = S.card.choose 2 := card_product_filter_lt
  change S.card.choose 2 ≤ _
  rw [← cc,← parts]
  simpa using Nat.add_le_add bigBound tinyBound



theorem fiber_linear_170000 (A B : Finset ℕ) (r j : ℕ) (hr : r ≤ 170000)
    (bounded : ∀ a ∈ A, a < r)
    (unique : ∀ k ≤ r, (fiber A B k).card ≤ 1) :
    (fiber A B (r+j)).card ≤ 584+2*j := by
  let m := (fiber A B (r+j)).card
  have h := tail_fiber_bound A B r j bounded unique
  change m.choose 2 ≤ (r-1)+m*(j-1) at h
  rw [Nat.choose_two_right] at h
  by_contra! hc
  change 584+2*j < m at hc
  have lower := Nat.mul_le_mul_left m (show 584+2*j ≤ m-1 by omega)
  have upper := Nat.mul_le_mul_left m (show j-1 ≤ j by omega)
  have a : m*(m-1) ≤ 2*((r-1)+m*(j-1))+1 := by omega
  nlinarith only [a, lower, upper, hr, show r-1 ≤ r by omega, show 585 ≤ m by omega]

/-- Total high-side tail in base one million. -/
theorem tail_sum_bound (C : ℕ → ℕ) (hc : ∀ j, C j ≤ 586+2*j) (n k : ℕ) :
    (∑ j ∈ Finset.range n, (C (k+j) : ℚ)/1000000^j) ≤ 589+3*k := by
  induction n generalizing k with
  | zero => simp; positivity
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [add_zero,pow_zero,div_one]
    have id : (∑ j ∈ range n, (C (k+(j+1)) : ℚ)/1000000^(j+1)) =
        (∑ j ∈ range n, (C ((k+1)+j) : ℚ)/1000000^j)/1000000 := by
      rw [Finset.sum_div]
      apply sum_congr rfl; intro i hi
      rw [show k+(i+1)=k+1+i by omega, pow_succ, div_mul_eq_div_div]
    rw [id]
    have a : (C k : ℚ) ≤ 586+2*(k:ℚ) := by exact_mod_cast hc k
    have b := ih (k+1)
    push_cast at b
    linarith

theorem digits_one_gap (X Y k : ℕ)
    (hp : (k,X / 10^(6-k),Y / 10^(6-k)) ∈
      ([(1,1,4),(2,1,81),(2,71,4),(3,1,854),(3,701,81),(3,771,4)] :
        List (ℕ × ℕ × ℕ))) :
    2574*X+2331*Y+1221905 ≤ 2000000000 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hp
  rcases hp with h|h|h|h|h|h <;> rcases h with ⟨rfl,hx,hy⟩ <;> norm_num at hx hy <;> omega



/-- The exact high-side product leaves less than 1.2 million of weighted slack
when the standardized convolution tail is at most 589. -/
theorem high_slack (U V X Y e f W N T : ℚ)
    (x0 : 0 ≤ X) (y0 : 0 ≤ Y)
    (hu : U ≤ 777/1000+1/1000000) (hv : V ≤ 858/1000+1/1000000)
    (hx : X+e ≤ 1000000) (hy : Y+f ≤ 1000000)
    (he : 0 ≤ e) (he' : e ≤ 1) (hf : 0 ≤ f) (hf' : f ≤ 1)
    (hw : 1000000 ≤ W) (hn : 1000000*W ≤ N)
    (hT : T ≤ 589)
    (prod : 3*(U+(X+e)/(1000000*W))*(V+(Y+f)/(1000000*W))+2/N^2 = 2)
    (trunc : 3*U*V = 2*(1-1/W) + 2*(1-1/1000000)*T/(1000000*W)) :
    2000000000-2574*X-2331*Y < 1200000 := by
  have wp : 0 < W := by linarith
  have np : 0 < N := by linarith
  have id : 2000000 = 2*(1-1/1000000)*T +
      3*V*(X+e)+3*U*(Y+f)+3*(X+e)*(Y+f)/(1000000*W)+2*(1000000*W)/N^2 := by
    linear_combination (norm := field_simp [ne_of_gt wp,ne_of_gt np] <;> ring)
      -1000000*W*prod + 1000000*W*trunc
  have av := mul_le_mul hv (show X+e ≤ X+1 by linarith) (by linarith : 0 ≤ X+e)
    (by norm_num : (0:ℚ) ≤ 858/1000+1/1000000)
  have au := mul_le_mul hu (show Y+f ≤ Y+1 by linarith) (by linarith : 0 ≤ Y+f)
    (by norm_num : (0:ℚ) ≤ 777/1000+1/1000000)
  have ap := mul_le_mul hx hy (by linarith : 0 ≤ Y+f) (by norm_num : (0:ℚ) ≤ 1000000)
  have cr : 3*(X+e)*(Y+f)/(1000000*W) ≤ 3 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [ap,hw]
  have nn := mul_le_mul_of_nonneg_left (show 1 ≤ N by linarith) np.le
  have last : 2*(1000000*W)/N^2 ≤ 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hn,nn]
  linarith only [id,av,au,cr,last,hT,hx,hy,he,hf]



theorem fiber_poly (A B : Finset ℕ) (r : ℕ) (z : ℚ)
    (ab : ∀ a ∈ A, a < r) (bb : ∀ b ∈ B, b < r) :
    (∑ a ∈ A, z^a)*(∑ b ∈ B, z^b) =
      ∑ k ∈ range ((r+1)+r), ((fiber A B k).card:ℚ)*z^k := by
  let G := A ×ˢ B
  let F := fun (k : ℕ) => G.filter fun p => p.1+p.2=k
  have cc (k : ℕ) : (F k).card = (fiber A B k).card := by
    apply card_bij (fun (p : ℕ × ℕ) _ => p.1)
    · intro p hp
      obtain ⟨pg,pk⟩ := mem_filter.mp hp
      obtain ⟨pa,pb⟩ := mem_product.mp pg
      exact mem_filter.mpr ⟨pa,by omega,(show k-p.1=p.2 by omega) ▸ pb⟩
    · intro u hu v hv e
      have hu' := (mem_filter.mp hu).2
      have hv' := (mem_filter.mp hv).2
      exact Prod.ext e (by omega)
    · intro b hb
      obtain ⟨ba,bk,bm⟩ := mem_filter.mp hb
      exact ⟨(b,k-b),mem_filter.mpr ⟨mem_product.mpr ⟨ba,bm⟩,by dsimp; omega⟩,rfl⟩
  calc
    _ = ∑ p ∈ G, z^(p.1+p.2) := by
      simp only [G,Finset.sum_product,pow_add,Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_comm
    _ = ∑ k ∈ range ((r+1)+r), ∑ p ∈ F k, z^(p.1+p.2) := by
      symm
      apply Finset.sum_fiberwise_of_maps_to
      intro p hp
      obtain ⟨pa,pb⟩ := mem_product.mp hp
      have := ab p.1 pa
      have := bb p.2 pb
      exact mem_range.mpr (by omega)
    _ = _ := by
      apply sum_congr rfl; intro k hk
      rw [← cc k]
      calc
        _ = ∑ _p ∈ F k, z^k := by
          apply sum_congr rfl; intro p hp
          rw [(mem_filter.mp hp).2]
        _ = _ := by simp

def highPrefix (A : Finset ℕ) (head : ℚ) :=
  head * ∑ a ∈ A, (1 / 1000000 : ℚ)^a

theorem convolution_trunc (A B : Finset ℕ) (r : ℕ)
    (ab : ∀ a ∈ A, a < r) (bb : ∀ b ∈ B, b < r)
    (one : ∀ k < r, (fiber A B k).card=1) (gap : (fiber A B r).card=0) :
    let W := (1000000:ℚ)^r
    let T := ∑ j ∈ range r, ((fiber A B (r+(1+j))).card:ℚ)/1000000^j
    3*highPrefix A (777/1000)*highPrefix B (858/1000) =
       2*(1-1/W) + 2*(1-1/1000000)*T/(1000000*W) := by
  let z := (1/1000000:ℚ)
  have eq := fiber_poly A B r z ab bb
  rw [sum_range_add, sum_range_succ, gap, Nat.cast_zero, zero_mul,add_zero] at eq
  have init : (∑ x ∈ range r, ((fiber A B x).card:ℚ)*z^x) = ∑ x ∈ range r,z^x := by
    apply sum_congr rfl; intro x hx
    simp [one _ (mem_range.mp hx)]
  rw [init] at eq
  let T := ∑ j ∈ range r, ((fiber A B (r+(1+j))).card:ℚ)/1000000^j
  have tail : (∑ x ∈ range r, ((fiber A B (r+1+x)).card:ℚ)*z^(r+1+x)) = z^(r+1)*T := by
    rw [Finset.mul_sum]
    apply sum_congr rfl; intro x hx
    rw [←Nat.add_assoc r 1 x,pow_add z (r+1) x, div_eq_mul_one_div, ←one_div_pow]
    change _ * (z^(r+1)*z^x) = z^(r+1)*(_*z^x)
    ring
  rw [tail] at eq
  have geom := geom_sum_mul z r
  have Z : z^(r+1) = 1/(1000000*(1000000:ℚ)^r) := by
    simp [z,pow_succ,one_div_pow,mul_comm]
  rw [Z] at eq
  change 3*highPrefix A (777/1000)*highPrefix B (858/1000) =
    2*(1-1/(1000000:ℚ)^r)+2*(1-1/1000000)*T/(1000000*1000000^r)
  unfold highPrefix
  change 3*(777/1000*(∑ a ∈ A,z^a))*(858/1000*(∑ b ∈ B,z^b)) = _
  have Zr : z^r=1/(1000000:ℚ)^r := one_div_pow _ _
  rw [Zr] at geom
  dsimp [z] at geom
  linear_combination (norm := ring) (1999998/1000000 : ℚ)*eq - 2*geom



theorem highPrefix_bound (A : Finset ℕ) (r : ℕ) (d : ℚ) (hn : 0 ≤ d)
    (hd : d ≤ 999999/1000000) (ab : ∀ a∈A, a<r) :
    highPrefix A d ≤ d+1/1000000 := by
  let z := (1/1000000:ℚ)
  have hsum : (∑ i ∈ A,z^i) ≤ ∑ i ∈ range r,z^i := by
    apply sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (ab i hi))
    intro i hi hn
    positivity
  have geom := geom_sum_mul z r
  have zp : 0 ≤ z^r := by positivity
  have h : (∑ i ∈ range r,z^i) ≤ 1000000/999999 := by
    change (∑ i ∈ range r,z^i)*(1/1000000-1)=_ at geom
    linarith
  have := mul_le_mul_of_nonneg_left (hsum.trans h) hn
  unfold highPrefix
  change d * (∑ i ∈ A,z^i) ≤ _
  linarith

/-- A first departure at one of the six digit-one prefixes requires at least
170001 standard blocks beforehand. The declared normalized digits may have
arbitrary suffixes in [0,1]. -/
theorem digit_one_departure_after_170000 (A B : Finset ℕ) (r X Y k : ℕ)
    (rp : 0<r) (ab : ∀ a∈A,a<r) (bb : ∀ b∈B,b<r)
    (one : ∀ n<r, (fiber A B n).card=1) (gap : (fiber A B r).card=0)
    (hp : (k,X / 10^(6-k),Y / 10^(6-k)) ∈
      ([(1,1,4),(2,1,81),(2,71,4),(3,1,854),(3,701,81),(3,771,4)] :
        List (ℕ × ℕ × ℕ))) (hx : X<1000000) (hy : Y<1000000)
    (e f N : ℚ) (he : 0≤e) (he' : e≤1) (hf : 0≤f) (hf' : f≤1)
    (hn : 1000000*(1000000:ℚ)^r ≤ N)
    (prod : 3*(highPrefix A (777/1000)+((X:ℚ)+e)/(1000000*1000000^r))*
      (highPrefix B (858/1000)+((Y:ℚ)+f)/(1000000*1000000^r))+2/N^2=2) :
    170000<r := by
  by_contra! hr
  have un : ∀ n≤r, (fiber A B n).card ≤ 1 := by
    intro n h; rcases lt_or_eq_of_le h with h|rfl
    · rw [one n h]
    · rw [gap]; decide
  let C := fun j => (fiber A B (r+(1+j))).card
  have cb (j : ℕ) : C j ≤ 586+2*j := by
    have := fiber_linear_170000 A B r (1+j) hr ab un
    dsimp [C]; omega
  have sum := tail_sum_bound C cb r 0
  simp only [Nat.zero_add, Nat.cast_zero, mul_zero,add_zero] at sum
  have hu := highPrefix_bound A r (777/1000) (by norm_num) (by norm_num) ab
  have hv := highPrefix_bound B r (858/1000) (by norm_num) (by norm_num) bb
  have w : (1000000:ℚ) ≤ 1000000^r := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 1000000) rp
  have hx' : (X:ℚ) ≤ 999999 := by exact_mod_cast (show X≤999999 by omega)
  have hy' : (Y:ℚ) ≤ 999999 := by exact_mod_cast (show Y≤999999 by omega)
  have small := high_slack _ _ (X:ℚ) (Y:ℚ) e f _ N _ (by positivity) (by positivity) hu hv
    (by linarith) (by linarith) he he' hf hf' w hn sum prod (convolution_trunc A B r ab bb one gap)
  have big : 2574*(X:ℚ)+2331*(Y:ℚ)+1221905 ≤ 2000000000 := by
    exact_mod_cast digits_one_gap X Y k hp
  linarith

end SixesCarry

/-! Block-reading identities adapted from @intellicoins1’s PR #151069,
which builds on @yantisj2’s two-ended decimal tests in #116127.
The finite-fiber estimate and the exclusion threshold are independent. -/
namespace SixesCarry
open Finset
lemma high_fold (s : List ℕ) (r : ℕ) (hr : 6*r  ≤  s.length) :
    (∑ i ∈ range r, ((Nat.ofDigits (10:ℕ) (((s.drop (6*i)).take 6).reverse) : ℕ) : ℤ) *
        (1000000:ℤ)^(r-1-i)) =
      ((Nat.ofDigits (10:ℕ) ((s.take (6*r)).reverse) : ℕ) : ℤ) := by
  induction r with
  | zero => simp [Nat.ofDigits]
  | succ r ih =>
    rw [sum_range_succ]
    have prev : 6*r  ≤  s.length := by omega
    have eq : (∑ i ∈ range r, ((Nat.ofDigits (10:ℕ) (((s.drop (6*i)).take 6).reverse) : ℕ) : ℤ) *
        (1000000:ℤ)^(r+1-1-i)) =
        1000000 * ∑ i ∈ range r, ((Nat.ofDigits (10:ℕ) (((s.drop (6*i)).take 6).reverse) : ℕ) : ℤ) *
          (1000000:ℤ)^(r-1-i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have ilt : i < r := mem_range.mp hi
      rw [show r+1-1-i = (r-1-i)+1 by omega, pow_succ]
      ring
    rw [eq, ih prev]
    rw [show 6*(r+1) = 6*r+6 by omega, List.take_add, List.reverse_append, Nat.ofDigits_append]
    have blockLen : (((s.drop (6*r)).take 6).reverse).length = 6 := by
      simp only [List.length_reverse, List.length_take, List.length_drop]
      omega
    rw [blockLen]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring

/-- Read the complete six-digit blocks as a base-million trailing value. -/
lemma low_fold (s : List ℕ) (r : ℕ) (hr : 6*r  ≤  s.length) :
    (∑ i ∈ range r, ((Nat.ofDigits (10:ℕ) ((s.drop (6*i)).take 6) : ℕ) : ℤ) *
        (1000000:ℤ)^i) =
      ((Nat.ofDigits (10:ℕ) (s.take (6*r)) : ℕ) : ℤ) := by
  induction r with
  | zero => simp [Nat.ofDigits]
  | succ r ih =>
    rw [sum_range_succ, ih (by omega)]
    rw [show 6*(r+1) = 6*r+6 by omega, List.take_add, Nat.ofDigits_append,
      List.length_take_of_le (by omega : 6*r  ≤  s.length)]
    push_cast
    rw [pow_mul]
    ring


abbrev hi (s : List ℕ) := Nat.ofDigits 10 s.reverse
abbrev lo (s : List ℕ) := Nat.ofDigits 10 s
def block (s : List ℕ) (i : ℕ) := (s.drop (6*i)).take 6
def flags (s : List ℕ) (r d : ℕ) := (range r).filter fun i => hi (block s i) = d

theorem low_digits_unique (A B : Finset ℕ) (r : ℕ) (hr : r  ≤  170000)
    (ab : ∀ a ∈ A,a<r) (bb : ∀ b ∈ B,b<r)
    (lowTest : (1000000:ℤ)^r ∣ 1999998*(∑ i∈A,(1000000:ℤ)^i)*(∑ i∈B,(1000000:ℤ)^i)+2) :
    ∀ k<r, (fiber A B k).card=1 := by
  let C := fun k => (fiber A B k).card
  let L := r+1+r
  let base : ℤ := 1000000
  have poly : (∑ a∈A,base^a)*(∑ b∈B,base^b)=∑ k∈range L,(C k:ℤ)*base^k := by
    dsimp [base,C,L]
    exact_mod_cast fiber_poly A B r (1000000:ℚ) ab bb
  rw [mul_assoc] at lowTest
  change base^r ∣ 1999998*((∑ i∈A,base^i)*(∑ i∈B,base^i))+2 at lowTest
  rw [poly] at lowTest
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro kr
    have KL : L = (k+1)+(L-(k+1)) := by dsimp [L]; omega
    have repr : ∃ z : ℤ, (∑ i∈range L, (C i:ℤ)*base^i) =
        (∑ i∈range k,base^i)+(C k:ℤ)*base^k+base^(k+1)*z := by
      refine ⟨∑ i∈range (L-(k+1)),(C (k+1+i):ℤ)*base^i,?_⟩
      conv_lhs => rw [KL,sum_range_add,sum_range_succ]
      have prior : (∑ i∈range k,(C i:ℤ)*base^i)=∑ i∈range k,base^i := by
        apply sum_congr rfl; intro i hi
        have hx : C i=1 := ih _ (mem_range.mp hi) (lt_trans (mem_range.mp hi) kr)
        simp [hx]
      rw [prior, mul_sum]
      congr 1; apply sum_congr rfl; intro i hi; rw [pow_add]; ring
    obtain ⟨z,hz⟩ := repr
    have dvdK := dvd_trans (pow_dvd_pow base (show k+1  ≤  r by omega)) lowTest
    obtain ⟨w,hw⟩ := dvdK
    rw [hz] at hw
    have geom := geom_sum_mul base k
    have form : base^k*(1999998*(C k:ℤ)+2) = base^k*(base*(w-1999998*z)) := by
      rw [pow_succ] at hw
      norm_num only [base] at hw geom ⊢
      linear_combination hw - 2*geom
    have e := mul_left_cancel₀ (a:=base^k) (by dsimp [base]; positivity) form
    have bound : C k  ≤  r := by
      apply le_trans (Finset.card_le_card (filter_subset _ _))
      simpa using Finset.card_le_card (show A⊆range r from fun i hi => mem_range.mpr (ab i hi))
    have small : (C k:ℤ)  ≤  170000 := by exact_mod_cast bound.trans hr
    dsimp [base] at e
    change C k = 1
    omega

theorem sum_on_flags {K : Type*} [CommSemiring K] (I : Finset ℕ) (f : ℕ → K)
    (d : K) (v : ℕ → K) (p : ℕ → Prop) [DecidablePred p]
    (hv : ∀ i ∈ I, v i = if p i then d else 0) :
    (∑ i∈I,v i*f i) = d*∑ i∈I.filter p,f i := by
  rw [Finset.mul_sum,Finset.sum_filter]
  apply sum_congr rfl; intro i hi; rw [hv _ hi]; split <;> simp_all

theorem cast_fold (s : List ℕ) (r d : ℕ) (hr : 6*r  ≤  s.length)
    (pure : ∀ i<r, hi (block s i)=0 ∨ hi (block s i)=d) :
    (hi (s.take (6*r)):ℚ) / 1000000^r = highPrefix (flags s r d) ((d:ℚ)/1000000) := by
  have ft := high_fold s r hr
  have ft' : (hi (s.take (6*r)):ℚ) =
     ∑ i∈range r,(hi (block s i):ℚ)*(1000000:ℚ)^(r-1-i) := by exact_mod_cast ft.symm
  rw [ft']
  have id := sum_on_flags (range r) (fun i => (1000000:ℚ)^(r-1-i)) (d:ℚ)
     (fun i => (hi (block s i):ℚ)) (fun i => hi (block s i)=d) (by
       intro i hi
       split_ifs with h
       · exact_mod_cast h
       · exact_mod_cast (pure i (mem_range.mp hi)).resolve_right h)
  rw [id,highPrefix]
  change ((d:ℚ) * ∑ i∈flags s r d, (1000000:ℚ)^(r-1-i))/1000000^r =
      ((d:ℚ)/1000000)*∑ i∈flags s r d,(1/1000000:ℚ)^i
  rw [mul_div_assoc,Finset.sum_div]
  have one (i : ℕ) (h : i∈flags s r d) : (1000000:ℚ)^(r-1-i)/1000000^r =
         (1/1000000:ℚ)*(1/1000000:ℚ)^i := by
    have ir := mem_range.mp (mem_filter.mp h).1
    have e : (1000000:ℚ)^r=(1000000:ℚ)^(r-1-i)*1000000^i*1000000 := by
      rw [←pow_add,←pow_succ]; congr 1; omega
    rw [e,one_div_pow]; field_simp
  calc
    _ = (d:ℚ) * ∑ i∈flags s r d, ((1/1000000:ℚ)*(1/1000000:ℚ)^i) := by
      congr 1; apply sum_congr rfl; exact one
    _ = _ := by rw [←Finset.mul_sum]; ring

theorem hi_append (u v : List ℕ) : hi (u++v) = hi u * 10^v.length + hi v := by
  simp only [hi,List.reverse_append,Nat.ofDigits_append,List.length_reverse]
  ring

theorem hi_lt (s : List ℕ) (sm : ∀ d∈s,d<10) : hi s < 10^s.length := by
  simpa only [List.length_reverse] using
    Nat.ofDigits_lt_base_pow_length (b:=10) (l:=s.reverse) (by decide)
      (fun x hx => sm _ (List.mem_reverse.mp hx))

theorem leading_quot (s : List ℕ) (sm : ∀ d∈s,d<10) (k : ℕ) :
    hi (s.take k) = hi s / 10^(s.length-k) := by
  have id := hi_append (s.take k) (s.drop k)
  rw [List.take_append_drop,List.length_drop] at id
  have h := hi_lt (s.drop k) (fun x hx => sm _ (List.mem_of_mem_drop hx))
  rw [List.length_drop] at h
  rw [id, Nat.mul_comm (hi (s.take k)), Nat.mul_add_div (by positivity),Nat.div_eq_of_lt h,Nat.add_zero]

theorem word_normalize (s : List ℕ) (r d : ℕ) (room : 6*(r+1) ≤ s.length)
    (sm : ∀ x∈s,x<10) (pure : ∀ i<r, hi (block s i)=0 ∨ hi (block s i)=d) :
    ∃ e : ℚ, 0 ≤ e ∧ e ≤ 1 ∧
      (hi s:ℚ)/10^s.length = highPrefix (flags s r d) ((d:ℚ)/1000000) +
         ((hi (block s r):ℚ)+e)/(1000000*1000000^r) := by
  let n := 6*(r+1)
  let P := 10^(s.length-n)
  have plen : ((s.drop (6*r)).take 6).length=6 := by simp; omega
  have eq := hi_append (s.take (6*r)) (block s r)
  have split : s.take (6*r)++block s r = s.take n := by
    dsimp [n,block]; rw [←List.take_add]; congr 1
  rw [split] at eq
  change hi (s.take n)=hi (s.take (6*r))*10^((s.drop (6*r)).take 6).length+hi (block s r) at eq
  rw [plen] at eq
  have outer := hi_append (s.take n) (s.drop n)
  rw [List.take_append_drop,List.length_drop,eq] at outer
  have out : (hi s:ℚ) = ((hi (s.take (6*r)):ℚ)*1000000+hi (block s r))*P+hi (s.drop n) := by
    exact_mod_cast outer
  have ppos : (0:ℚ)<P := by dsimp [P]; positivity
  have tail := hi_lt (s.drop n) (fun x hx => sm _ (List.mem_of_mem_drop hx))
  rw [List.length_drop] at tail
  have tail' : (hi (s.drop n):ℚ)  ≤  (P:ℚ) := by exact_mod_cast tail.le
  have eqpow : (10:ℚ)^s.length = (1000000*(1000000:ℚ)^r)*(P:ℚ) := by
    change (10:ℚ)^s.length = _ * ↑((10:ℕ)^(s.length-n))
    push_cast
    rw [show (1000000:ℚ)=(10:ℚ)^6 by norm_num,←pow_mul,←pow_add,←pow_add]
    congr 1; dsimp [n]; omega
  refine ⟨(hi (s.drop n):ℚ)/P,by positivity,(div_le_one ppos).mpr tail',?_⟩
  rw [←cast_fold s r d (by omega) pure, eqpow]
  rw [out]
  field_simp; ring

theorem prefix_low_fold (s : List ℕ) (r d c : ℕ) (room : 6*r  ≤  s.length)
    (pure : ∀ i<r, lo (block s i)=if hi (block s i)=d then c else 0) :
    (lo (s.take (6*r)):ℤ)=(c:ℤ)*∑ i∈flags s r d,(1000000:ℤ)^i := by
  rw [←low_fold s r room]
  apply sum_on_flags
  intro i hi
  exact_mod_cast pure _ (mem_range.mp hi)

theorem low_word_test (s : List ℕ) (r : ℕ) (room : 6*r  ≤  s.length)
    (prod : 3*hi s*lo s+2=2*10^(2*s.length))
    (pa : ∀ i<r, lo (block s i)=if hi (block s i)=777000 then 777 else 0)
    (pb : ∀ i<r, lo (block s.reverse i)=if hi (block s.reverse i)=858000 then 858 else 0) :
    (1000000:ℤ)^r ∣ 1999998*(∑ i∈flags s r 777000,(1000000:ℤ)^i)*
      (∑ i∈flags s.reverse r 858000,(1000000:ℤ)^i)+2 := by
  let k:=6*r
  have md (w : List ℕ) (hr : k ≤ w.length) : lo w ≡ lo (w.take k) [MOD 10^k] := by
    have eq : lo w=lo (w.take k)+10^k*lo (w.drop k) := by
      calc
        _ = lo ((w.take k)++(w.drop k)) := by rw [List.take_append_drop]
        _ = _ := by rw [lo,Nat.ofDigits_append,List.length_take_of_le hr]
    change lo w % _=lo (w.take k)%_
    rw [eq,Nat.add_mul_mod_self_left]
  have hr' : k ≤ s.reverse.length := by simpa [k] using room
  have hs := (md s.reverse hr').mul (md s room)
  have hl := (hs.mul_left 3).add_right 2
  change 3*(hi s*lo s)+2 ≡ 3*(lo (s.reverse.take k)*lo (s.take k))+2 [MOD 10^k] at hl
  rw [←Nat.mul_assoc,prod] at hl
  have dvd : 10^k ∣ 2*10^(2*s.length) :=
    dvd_mul_of_dvd_right (pow_dvd_pow 10 (by dsimp [k]; omega)) _
  have lowNat := (Nat.modEq_zero_iff_dvd).mp (hl.symm.trans (Nat.modEq_zero_iff_dvd.mpr dvd))
  have lowInt : (10:ℤ)^k ∣ 3*((lo (s.reverse.take k):ℤ)*lo (s.take k))+2 := by exact_mod_cast lowNat
  rw [prefix_low_fold s.reverse r 858000 858 hr' pb, prefix_low_fold s r 777000 777 room pa] at lowInt
  convert lowInt using 1
  · dsimp [k]; rw [pow_mul]; norm_num
  · ring

theorem positive_prefix (S : Finset ℕ) (d : ℚ) (h : 0∈S) (dn : 0 ≤ d) :
    d  ≤  highPrefix S d := by
  have ub := Finset.single_le_sum (f:=fun i => (1/1000000:ℚ)^i) (s:=S) (fun _ _ => by positivity) h
  simp only [pow_zero] at ub
  simpa [highPrefix] using mul_le_mul_of_nonneg_left ub dn

theorem low_mass (A B : Finset ℕ) (r : ℕ)
    (ab : ∀ a∈A,a<r) (bb : ∀ b∈B,b<r)
    (allp : ∀ k ≤ r, 1  ≤  (fiber A B k).card) :
    2*(1-1/(1000000*(1000000:ℚ)^r))  ≤ 
       3*highPrefix A (777/1000)*highPrefix B (858/1000) := by
  let z := (1/1000000:ℚ)
  let C := fun k => ((fiber A B k).card:ℚ)
  have positive (k : ℕ) : 0 ≤ C k*z^k := by dsimp [C]; positivity
  have bound : (∑ k∈range (r+1),z^k)  ≤  ∑ k∈range ((r+1)+r), C k * z^k := by
    calc
      _  ≤  ∑ k∈range (r+1), C k * z^k := by
        apply Finset.sum_le_sum; intro k hk
        have hk' := Finset.mem_range.mp hk
        have ca : (1:ℚ)  ≤  C k := by dsimp [C]; exact_mod_cast allp k (by omega)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right ca (by positivity : 0 ≤ z^k)
      _  ≤  _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => positive i)
  have poly := fiber_poly A B r z ab bb
  have geom := geom_sum_mul z (r+1)
  have Z : z^(r+1) = 1/(1000000*(1000000:ℚ)^r) := by simp [z,pow_succ,mul_comm]
  rw [Z] at geom
  change (∑ k ∈ range (r+1), z^k)*(1/1000000-1) = _ at geom
  change 2*(1-1/(1000000*(1000000:ℚ)^r))  ≤ 
    3*((777/1000:ℚ)*∑ i∈A,z^i)*((858/1000:ℚ)*∑ i∈B,z^i)
  change _  ≤  ∑ k∈range ((r+1)+r), ((fiber A B k).card:ℚ)*z^k at bound
  rw [←poly] at bound
  linarith only [geom,bound]

theorem normalized_gap (A B : Finset ℕ) (r X Y : ℕ) (rp : 0<r)
    (ab : ∀ a∈A,a<r) (bb : ∀ b∈B,b<r)
    (one : ∀ k<r,(fiber A B k).card=1) (nz : X+Y≥3)
    (e f N : ℚ) (he : 0 ≤ e) (hf : 0 ≤ f) (np : 0<N)
    (prod : 3*(highPrefix A (777/1000)+((X:ℚ)+e)/(1000000*1000000^r))*
      (highPrefix B (858/1000)+((Y:ℚ)+f)/(1000000*1000000^r))+2/N^2=2) :
    (fiber A B r).card=0 := by
  by_contra hn
  have ha (k : ℕ) (hk : k ≤ r) : 1 ≤ (fiber A B k).card := by
    rcases lt_or_eq_of_le hk with h|rfl
    · rw [one _ h]
    · omega
  have mass := low_mass A B r ab bb ha
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (by rw [one 0 rp]; decide : 0<(fiber A B 0).card)
  obtain ⟨au,ule,bu⟩ := mem_filter.mp hu
  have uz : u=0 := by omega
  subst u
  simp only [Nat.sub_zero] at bu
  let U:=highPrefix A (777/1000)
  let V:=highPrefix B (858/1000)
  let D:ℚ:=1000000*(1000000:ℚ)^r
  have up : (777/1000:ℚ)  ≤  U := positive_prefix A _ au (by norm_num)
  have vp : (858/1000:ℚ)  ≤  V := positive_prefix B _ bu (by norm_num)
  have dp : 0<D := by dsimp [D]; positivity
  change 2*(1-1/D)  ≤  3*U*V at mass
  change 3*(U+((X:ℚ)+e)/D)*(V+((Y:ℚ)+f)/D)+2/N^2=2 at prod
  have eq : 3*U*V*D + 3*U*(Y+f)+3*V*(X+e)+3*(X+e)*(Y+f)/D+2*D/N^2 = 2*D := by
    linear_combination (norm := field_simp [ne_of_gt dp,ne_of_gt np] <;> ring) D*prod
  have m := mul_le_mul_of_nonneg_right mass dp.le
  have id : 2*(1-1/D)*D = 2*D-2 := by field_simp
  rw [id] at m
  have xu : (777/1000:ℚ)*(Y+f)  ≤  U*(Y+f) := mul_le_mul_of_nonneg_right up (by positivity)
  have xv : (858/1000:ℚ)*(X+e)  ≤  V*(X+e) := mul_le_mul_of_nonneg_right vp (by positivity)
  have sum : (3:ℚ)  ≤  (X:ℚ)+(Y:ℚ) := by exact_mod_cast nz
  linarith only [sum,eq,m,xu,xv,he,hf,(show (0:ℚ) ≤ X by positivity),
    (show (0:ℚ) ≤ Y by positivity),(show (0:ℚ) ≤ 3*(X+e)*(Y+f)/D by positivity),
    (show (0:ℚ) ≤ 2*D/N^2 by positivity)]

lemma reversed_block_values (xs : List ℕ) (hlen : xs.length = 6)
    (hsmall : ∀ d ∈ xs, d < 10) :
    (Nat.ofDigits 10 xs = 0 → xs = [0,0,0,0,0,0]) ∧
    (Nat.ofDigits 10 xs = 777000 → xs = [0,0,0,7,7,7]) ∧
    (Nat.ofDigits 10 xs = 858000 → xs = [0,0,0,8,5,8]) := by
  constructor
  · intro hz
    exact Nat.ofDigits_inj_of_len_eq (by decide : 1<10) hlen hsmall (by simp) hz
  · constructor
    · intro hz
      exact Nat.ofDigits_inj_of_len_eq (by decide : 1<10) hlen hsmall (by simp) hz
    · intro hz
      exact Nat.ofDigits_inj_of_len_eq (by decide : 1<10) hlen hsmall (by simp) hz


theorem digit_one_word_bound (s : List ℕ) (r k : ℕ)
    (small : ∀ d ∈ s, d < 10) (rp : 0 < r) (room : 6*(r+1) ≤ s.length)
    (prev : ∀ i < r,
       (hi (block s i)=0 ∨ hi (block s i)=777000) ∧
       (hi (block s.reverse i)=0 ∨ hi (block s.reverse i)=858000))
    (head : (k,hi ((block s r).take k),hi ((block s.reverse r).take k)) ∈
      ([(1,1,4),(2,1,81),(2,71,4),(3,1,854),(3,701,81),(3,771,4)] :
        List (ℕ × ℕ × ℕ)))
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2=2*10^(2*s.length)) :
    170000<r ∧ 1020012 ≤ s.length := by
  suffices h : 170000<r from ⟨h,by omega⟩
  by_contra! hr
  let A := flags s r 777000
  let B := flags s.reverse r 858000
  let X := hi (block s r)
  let Y := hi (block s.reverse r)
  let N := (10:ℚ)^s.length
  have pA (i : ℕ) (h : i<r) := (prev i h).1
  have pB (i : ℕ) (h : i<r) := (prev i h).2
  have smR (d : ℕ) (h : d∈s.reverse) := small d (List.mem_reverse.mp h)
  have roomR : 6*(r+1) ≤ s.reverse.length := by simpa using room
  have blockLen (w : List ℕ) (rw : 6*(r+1) ≤ w.length) (i : ℕ) (h : i ≤ r) :
       (block w i).length = 6 := by simp [block]; omega
  have blockDigits (w : List ℕ) (sm : ∀ d∈w,d<10) (i d : ℕ) (h : d∈block w i) :
       d<10 := sm d (List.mem_of_mem_drop (List.mem_of_mem_take h))
  have reverseVals (w : List ℕ) (rw : 6*(r+1) ≤ w.length) (sm : ∀ d∈w,d<10)
      (i : ℕ) (ir : i<r) := reversed_block_values (block w i).reverse
        (by rw [List.length_reverse,blockLen w rw i ir.le])
        (fun d hd => blockDigits w sm i d (List.mem_reverse.mp hd))
  have lA (i : ℕ) (ir : i<r) : lo (block s i)= if hi (block s i)=777000 then 777 else 0 := by
    obtain ⟨z,v,_⟩ := reverseVals s room small i ir
    rcases pA i ir with h|h
    · rw [if_neg (by omega)]
      have eq := congrArg List.reverse (z h)
      simp only [List.reverse_reverse] at eq; rw [eq]; decide
    · rw [if_pos h]
      have eq := congrArg List.reverse (v h)
      simp only [List.reverse_reverse] at eq; rw [eq]; decide
  have lB (i : ℕ) (ir : i<r) :
      lo (block s.reverse i)=if hi (block s.reverse i)=858000 then 858 else 0 := by
    obtain ⟨z,_,v⟩ := reverseVals s.reverse roomR smR i ir
    rcases pB i ir with h|h
    · rw [if_neg (by omega)]
      have eq := congrArg List.reverse (z h)
      simp only [List.reverse_reverse] at eq; rw [eq]; decide
    · rw [if_pos h]
      have eq := congrArg List.reverse (v h)
      simp only [List.reverse_reverse] at eq; rw [eq]; decide
  have ba : ∀ a∈A,a<r := fun a ha => mem_range.mp (mem_filter.mp ha).1
  have bb : ∀ b∈B,b<r := fun b hb => mem_range.mp (mem_filter.mp hb).1
  have one := low_digits_unique A B r hr ba bb (low_word_test s r (by omega) product lA lB)
  obtain ⟨e,he,he',a⟩ := word_normalize s r 777000 room small pA
  obtain ⟨f,hf,hf',b⟩ := word_normalize s.reverse r 858000 roomR smR pB
  rw [List.length_reverse] at b
  rw [show ((777000:ℕ):ℚ)/1000000=777/1000 by norm_num] at a
  rw [show ((858000:ℕ):ℚ)/1000000=858/1000 by norm_num] at b
  change (hi s:ℚ)/N = highPrefix A (777/1000)+(X+e)/(1000000*1000000^r) at a
  change (hi s.reverse:ℚ)/N = highPrefix B (858/1000)+(Y+f)/(1000000*1000000^r) at b
  have npos : 0<N := by dsimp [N]; positivity
  have eq : 3*(highPrefix A (777/1000)+(X+e)/(1000000*1000000^r))*
        (highPrefix B (858/1000)+(Y+f)/(1000000*1000000^r))+2/N^2=2 := by
    rw [←a,←b]
    have raw : 3*(hi s:ℚ)*(hi s.reverse:ℚ)+2=2*N^2 := by
      dsimp [hi,N]; rw [List.reverse_reverse,←pow_mul, Nat.mul_comm s.length 2]
      exact_mod_cast product
    linear_combination (norm := field_simp [ne_of_gt npos] <;> ring) (1/N^2)*raw
  have hn : 1000000*(1000000:ℚ)^r ≤ N := by
    dsimp [N]
    rw [show (1000000:ℚ)=(10:ℚ)^6 by norm_num,←pow_mul,←pow_add]
    apply pow_le_pow_right₀ (by norm_num); omega
  have hp := head
  rw [leading_quot (block s r) (blockDigits s small r),leading_quot (block s.reverse r)
    (blockDigits s.reverse smR r),blockLen s room r le_rfl,blockLen s.reverse roomR r le_rfl] at hp
  change (k,X/10^(6-k),Y/10^(6-k)) ∈ _ at hp
  have nz : X+Y≥3 := by
    have t := hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at t
    rcases t with h|h|h|h|h|h <;> rcases h with ⟨rfl,hx,hy⟩ <;> norm_num at hx hy <;> omega
  have gap := normalized_gap A B r X Y rp ba bb one nz e f N he hf npos eq
  have hx := hi_lt (block s r) (blockDigits s small r)
  have hy := hi_lt (block s.reverse r) (blockDigits s.reverse smR r)
  rw [blockLen s room r le_rfl] at hx
  rw [blockLen s.reverse roomR r le_rfl] at hy
  have final := digit_one_departure_after_170000 A B r X Y k rp ba bb one gap hp hx hy
    e f N he he' hf hf' hn eq
  omega


end SixesCarry

namespace SixesCarry

private theorem end_digit (w : List ℕ) (small : ∀ d∈w, d<10)
    (k : ℕ) (hk : 0<k) (hl : k ≤ w.length) :
    hi (w.take k) % 10 = w[k-1]'(by omega) := by
  cases k with
  | zero => omega
  | succ k =>
    have kw : k < w.length := by omega
    rw [List.take_succ_eq_append_getElem kw, hi_append]
    simp only [List.length_singleton,pow_one,hi,List.reverse_singleton,Nat.ofDigits_singleton,
      Nat.mul_add_mod_self_right,Nat.add_sub_cancel]
    exact Nat.mod_eq_of_lt (small _ (List.getElem_mem kw))

/-- The last digit of the listed short prefix is 1 on the first side.
It cannot coincide with any of the previously standardized blocks on the second side. -/
theorem digit_one_central_overlap (s : List ℕ) (r k : ℕ)
    (small : ∀ d ∈ s,d<10) (room : 6*(r+1) ≤ s.length)
    (prev : ∀ i<r, hi (block s.reverse i)=0 ∨ hi (block s.reverse i)=858000)
    (head : (k,hi ((block s r).take k),hi ((block s.reverse r).take k)) ∈
      ([(1,1,4),(2,1,81),(2,71,4),(3,1,854),(3,701,81),(3,771,4)] :
        List (ℕ × ℕ × ℕ))) :
    12*r+k ≤ s.length := by
  have hd := head
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hd
  have sizes : 0<k ∧ k≤3 ∧ hi ((block s r).take k) % 10 = 1 := by
    rcases hd with h|h|h|h|h|h <;> rcases h with ⟨rfl,x,_⟩ <;> rw [x] <;> decide
  obtain ⟨kp,ks,unit⟩ := sizes
  have lenL : (block s r).length=6 := by simp [block]; omega
  have kl : k ≤ (block s r).length := by omega
  rw [end_digit (block s r) (fun d h => small d (List.mem_of_mem_drop (List.mem_of_mem_take h)))
    k kp kl] at unit
  let t := 6*r+(k-1)
  have st : t<s.length := by dsimp [t]; omega
  have one : s[t]=1 := by
    have u : ((s.drop (6*r)).take 6)[k-1]? = some 1 := by
      rw [List.getElem?_eq_getElem (by change k-1 < (block s r).length; omega)]
      exact congrArg some unit
    rw [List.getElem?_take_of_lt (by omega : k-1<6),List.getElem?_drop] at u
    change s[t]? = _ at u
    simpa only [List.getElem?_eq_getElem st,Option.some.injEq] using u
  by_contra! h
  let j := s.length-1-t
  have jr : j<6*r := by dsimp [j,t]; omega
  have js : j<s.reverse.length := by dsimp [j]; simp only [List.length_reverse]; omega
  have onerev : s.reverse[j]=1 := by
    rw [List.getElem_reverse]
    simpa only [show s.length - 1 - j = t by dsimp [j]; omega] using one
  let i := j/6
  have ir : i<r := by dsimp [i]; omega
  have bi : (block s.reverse i).length=6 := by simp [block]; omega
  have off : 6*i+j%6=j := by dsimp [i]; omega
  have wi : j%6 < (block s.reverse i).length := by rw [bi]; omega
  have occurs : 1 ∈ block s.reverse i := by
    have v : (block s.reverse i)[j%6] = 1 := by
      simpa only [block,List.getElem_take,List.getElem_drop,off] using onerev
    rw [←v]; exact List.getElem_mem wi
  obtain ⟨zero,_,eight⟩ := reversed_block_values (block s.reverse i).reverse
      (by simpa using bi) (fun d hd => small d
        (List.mem_reverse.mp (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hd)))))
  have revoccurs := List.mem_reverse.mpr occurs
  rcases prev i ir with z|e
  · rw [zero z] at revoccurs; simp at revoccurs
  · rw [eight e] at revoccurs; simp at revoccurs

theorem digit_one_word_bound_doubled (s : List ℕ) (r k : ℕ)
    (small : ∀ d ∈ s, d < 10) (rp : 0 < r) (room : 6*(r+1) ≤ s.length)
    (prev : ∀ i < r,
       (hi (block s i)=0 ∨ hi (block s i)=777000) ∧
       (hi (block s.reverse i)=0 ∨ hi (block s.reverse i)=858000))
    (head : (k,hi ((block s r).take k),hi ((block s.reverse r).take k)) ∈
      ([(1,1,4),(2,1,81),(2,71,4),(3,1,854),(3,701,81),(3,771,4)] :
        List (ℕ × ℕ × ℕ)))
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2=2*10^(2*s.length)) :
    170000<r ∧ 12*r+k ≤ s.length ∧ 2040013 ≤ s.length := by
  have result := (digit_one_word_bound s r k small rp room prev head product).1
  have center := digit_one_central_overlap s r k small room (fun i hi => (prev i hi).2) head
  have hp : 0<k := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at head; omega
  exact ⟨result,center,by omega⟩

theorem admissible_length_after_overlap (n : ℕ) (h : 2040013 ≤ n)
    (ad : n % 297 ∈ ([0,66,165,264] : List ℕ)) : 2040060 ≤ n := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ad
  omega

end SixesCarry

theorem OMA.solution : OMA.R_oeis_a401895_R1_H3_R1_H1_R1.H1 := by
  intro s r k small rp room _ res limit _ prev head prod
  have long := SixesCarry.digit_one_word_bound_doubled s r k small rp room prev head prod
  exact (Nat.not_le_of_gt limit) (SixesCarry.admissible_length_after_overlap _ long.2.2 res)

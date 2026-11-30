import Mathlib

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

#print axioms tail_fiber_bound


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

#print axioms fiber_linear_170000
#print axioms tail_sum_bound
#print axioms digits_one_gap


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

#print axioms high_slack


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

#print axioms convolution_trunc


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

#print axioms digit_one_departure_after_170000
end SixesCarry

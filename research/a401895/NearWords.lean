import DeepWord
import NearTiling
namespace ReversalSixes.Near
open ReversalSixes.Deep
private theorem high_append (u v : List ℕ) : high (u++v) = high u * 10^v.length + high v := by
  simp only [high,low,List.reverse_append,Nat.ofDigits_append,List.length_reverse]; ring

private theorem high_lt (w : List ℕ) (hw : ∀ d∈w, d<10) : high w < 10^w.length := by
  simpa [high,low] using Nat.ofDigits_lt_base_pow_length (b:=10) (l:=w.reverse) (by decide)
    (fun d hd => hw d (List.mem_reverse.mp hd))

private theorem split_pair {k : ℕ} (u v : List ℕ) (hk : k ≤ v.length) :
    high (u++v) = high u*10^k*10^(v.length-k) + high (v.take k)*10^(v.length-k) + high (v.drop k) ∧
    low (u++v) ≡ low u + 10^u.length*low (v.take k) [MOD 10^u.length*10^k] := by
  have hl := List.length_take_of_le hk
  have hs : high v = high (v.take k)*10^(v.length-k)+high (v.drop k) := by
    simpa using high_append (v.take k) (v.drop k)
  have hs' : low v = low (v.take k)+10^k*low (v.drop k) := by
    simpa [low,hl] using (Nat.ofDigits_append (b:=10) (l1:=v.take k) (l2:=v.drop k))
  constructor
  · have poweq : 10^v.length = 10^k * 10^(v.length-k) := by rw [← pow_add,Nat.add_sub_of_le hk]
    rw [high_append,hs,poweq]; ring
  · have eq : low (u++v) = low u + 10^u.length*low (v.take k) + (10^u.length*10^k)*low (v.drop k) := by
      calc
        _ = low u + 10^u.length * low v := Nat.ofDigits_append
        _ = _ := by rw [hs']; ring
    rw [eq]; change (_ + _ * _) % _ = _ % _; rw [Nat.add_mul_mod_self_left]

/-- An arbitrary exact tiling cut of an oriented decimal reversal gives a path in
    the finite certificate, regardless of how many earlier six-digit blocks there are. -/
theorem admissible_near_cut (s : Seed) (δ : ℕ) (a b u v : List ℕ) (K : ℕ)
    (len : a.length=b.length) (tailLen : u.length=v.length) (fitsTail : K≤u.length)
    (hm : K ≤ a.length) (hD : 10^s.precision ≤ 10^a.length)
    (digitsU : ∀ d∈u, d<10) (digitsV : ∀ d∈v, d<10)
    (rev : (a++u).reverse = b++v)
    (eqn : 3*high (a++u)*high (b++v)+2=2*(10^a.length*10^u.length)^2)
    (hip : 3*high a*high b+2*10^a.length=2*(10^a.length)^2+δ) (err : 10^s.precision*δ ≤ 2*10^a.length)
    (lop : 3*low a*low b+2 ≡ 2*10^a.length [MOD 10^a.length*10^K])
    (ax : s.x*10^a.length ≤ high a*10^s.precision) (ax' : high a*10^s.precision ≤ (s.x+1)*10^a.length)
    (by₀ : s.y*10^a.length ≤ high b*10^s.precision) (by₁ : high b*10^s.precision ≤ (s.y+1)*10^a.length)
    (am : low a ≡ s.lowX [MOD 10^K]) (bm : low b ≡ s.lowY [MOD 10^K]) :
    Admissible s K (digitsAt u v K) := by
  have t : ∀ k≤K, Admissible s k (digitsAt u v k) := by
    intro k
    induction k with
    | zero => intro _; exact Admissible.start
    | succ i ih =>
      intro ik
      have iu : i<u.length := by omega
      have iv : i<v.length := by omega
      have rem : 10^u.length = 10^(i+1)*10^(u.length-(i+1)) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
      have left := split_pair a u (by omega : i+1≤u.length)
      have right := split_pair b v (by omega : i+1≤v.length)
      rw [← len,← tailLen] at right
      have hu := high_lt (u.take (i+1)) (fun d hd => digitsU d (List.mem_of_mem_take hd))
      have hv := high_lt (v.take (i+1)) (fun d hd => digitsV d (List.mem_of_mem_take hd))
      rw [List.length_take_of_le (by omega)] at hu hv
      have zu := high_lt (u.drop (i+1)) (fun d hd => digitsU d (List.mem_of_mem_drop hd))
      have zv := high_lt (v.drop (i+1)) (fun d hd => digitsV d (List.mem_of_mem_drop hd))
      rw [List.length_drop] at zu zv; rw [←tailLen] at zv
      have eq' := eqn
      rw [rem,←mul_assoc] at eq'
      have bounds := high_sandwich_near (by positivity : 0<10^s.precision) hD (by positivity) (by positivity)
        left.1 right.1 zu zv hu hv eq' hip err ax ax' by₀ by₁
      have rev₂ : (b++v).reverse = a++u := by rw [←rev,List.reverse_reverse]
      have el : 3*low (a++u)*low (b++v)+2 = 2*(10^a.length*10^(i+1)*10^(u.length-(i+1)))^2 := by
        simpa only [high,rev,rev₂,Nat.mul_right_comm 3] using eq'
      have div : 10^a.length*10^(i+1) ∣ 3*low (a++u)*low (b++v)+2 := by
        rw [el]; exact dvd_mul_of_dvd_right ((dvd_mul_right _ _).trans (dvd_pow_self _ (by decide : 2 ≠ 0))) _
      have localEq := (((left.2.mul_left 3).mul right.2).add_right 2).symm.trans (Nat.modEq_zero_iff_dvd.mpr div)
      have small := low_near (by positivity) (lop.of_dvd (Nat.mul_dvd_mul_left _ (pow_dvd_pow 10 ik))) (pow_dvd_pow 10 (by omega)) localEq
      have da := am.of_dvd (pow_dvd_pow 10 ik); have db := bm.of_dvd (pow_dvd_pow 10 ik)
      have dv := (((db.mul_right (low (u.take (i+1)))).add (da.mul_right (low (v.take (i+1))))).mul_left 3).add_left 2
      have last := dv.symm.trans (Nat.modEq_zero_iff_dvd.mpr small)
      have fit : fits s (10*10^i) (digitsAt u v (i+1)) = true := by
        apply decide_eq_true
        rw [←Nat.pow_succ']; exact ⟨bounds.1,bounds.2,last⟩
      rw [step_digits u v i iu iv] at fit ⊢
      exact .extend (ih (by omega)) (digitsU _ (List.getElem_mem _)) (digitsV _ (List.getElem_mem _)) fit
  exact t K le_rfl

private theorem prefix_info (w : List ℕ) (n : ℕ) (hn : n ≤ w.length)
    (hd : ∀ d∈w,d<10) :
    high (w.take n)*10^w.length ≤ high w*10^n ∧
    high w*10^n ≤ (high (w.take n)+1)*10^w.length ∧
    low w ≡ low (w.take n) [MOD 10^n] := by
  have plen := List.length_take_of_le hn
  have poweq : 10^n * 10^(w.length-n) = 10^w.length := by rw [←pow_add,Nat.add_sub_of_le hn]
  have hsplit : high w = high (w.take n)*10^(w.length-n)+high (w.drop n) := by
    calc
      high w = high (w.take n++w.drop n) := by rw [List.take_append_drop]
      _ = _ := by simp only [high,low,List.reverse_append,Nat.ofDigits_append,List.length_reverse,List.length_drop]; ring
  have small := Nat.ofDigits_lt_base_pow_length (b:=10) (l:=(w.drop n).reverse) (by decide)
    (fun d hd' => hd d (List.mem_of_mem_drop (List.mem_reverse.mp hd')))
  change high (w.drop n) < _ at small
  rw [List.length_reverse,List.length_drop] at small
  have up := Nat.mul_le_mul_right (10^n) small.le
  have lo := Nat.zero_le (high (w.drop n)*10^n)
  have hlow : low w = low (w.take n)+10^n*low (w.drop n) := by
    simpa only [low,plen,List.take_append_drop] using (Nat.ofDigits_append (b:=10) (l1:=w.take n) (l2:=w.drop n))
  refine ⟨?_,?_,?_⟩
  · rw [hsplit,←poweq]; nlinarith only [lo]
  · rw [hsplit,←poweq]; nlinarith only [up]
  · rw [hlow]; change (_+_*_)%_=_%_; rw [Nat.add_mul_mod_self_left]

/-- The untrusted enumerator supplies no decimal digits to this implication:
    the successive digits are extracted from the arbitrary input word itself. -/
theorem trace_of_near_exception (h : Head) (δ : ℕ) (a b u v : List ℕ)
    (len : a.length=b.length) (tl : u.length=v.length) (prefixLen : 174≤a.length) (tail : 174≤u.length)
    (valid : ∀ d∈a++u,d<10) (valid' : ∀ d∈b++v,d<10)
    (rev : (a++u).reverse=b++v)
    (eqn : 3*high (a++u)*high (b++v)+2=2*(10^a.length*10^u.length)^2)
    (hp : 3*high a*high b+2*10^a.length=2*(10^a.length)^2+δ) (err : D*δ≤2*10^a.length)
    (lp : 3*low a*low b+2 ≡ 2*10^a.length [MOD 10^a.length*D])
    (headX : high (a.take 174)=h.x) (headY : high (b.take 174)=h.y)
    (lastX : low (a.take 174)=h.revX) (lastY : low (b.take 174)=h.revY)
    (bad : exceptional (digitsAt u v 6)=true) : Trace h 174 1 ⟨0,0,0,0⟩ := by
  obtain ⟨ax,ax',am⟩ := prefix_info a 174 prefixLen (fun d hd => valid d (List.mem_append_left _ hd))
  obtain ⟨by₀,by₁,bm⟩ := prefix_info b 174 (by omega) (fun d hd => valid' d (List.mem_append_left _ hd))
  rw [headX] at ax ax'; rw [headY,←len] at by₀ by₁; rw [lastX] at am; rw [lastY] at bm
  have du : ∀ d∈u, d<10 := fun d hd => valid d (List.mem_append_right _ hd)
  have dv : ∀ d∈v, d<10 := fun d hd => valid' d (List.mem_append_right _ hd)
  have path : ∀ j i : ℕ, i+j=174 → Trace h j (10^i) (digitsAt u v i) := by
    intro j
    induction j with
    | zero => intro i hi; exact .done
    | succ j ih =>
      intro i hi
      have succ_le : i+1≤174 := by omega
      have step := step_digits u v i (by omega) (by omega)
      have ad := admissible_near_cut (toSeed h) δ a b u v (i+1) len tl (by omega) (by omega)
        (Nat.pow_le_pow_right (by decide) prefixLen) du dv rev eqn hp err (lp.of_dvd (Nat.mul_dvd_mul_left _ (pow_dvd_pow 10 succ_le))) ax ax' by₀ by₁
        (am.of_dvd (pow_dvd_pow _ succ_le)) (bm.of_dvd (pow_dvd_pow _ succ_le))
      have good {s k e} (q : Admissible s (k+1) e) : fits s (10*10^k) e=true := by
        cases q with | extend _ _ _ he => exact he
      refine .extend (du _ (List.getElem_mem (l:=u) (n:=i) (by omega))) (dv _ (List.getElem_mem (l:=v) (n:=i) (by omega))) ?_ ?_ ?_
      · rw [←step]; exact good ad
      · intro scale
        have ii : i=5 := Nat.pow_right_injective (by decide : 1<10) (show 10^i=10^5 from scale)
        subst i; rw [←step]; exact bad
      · rw [←step,←Nat.pow_succ']; exact ih (i+1) (by omega)
  exact path 174 0 rfl


end ReversalSixes.Near

import DeepComplete
import TilingWords

namespace ReversalSixes.Deep

def toSeed (h : Head) : Seed := ⟨h.x,h.y,h.revX,h.revY,174⟩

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
theorem trace_of_exception (h : Head) (a b u v : List ℕ)
    (len : a.length=b.length) (tl : u.length=v.length) (prefixLen : 174≤a.length) (tail : 174≤u.length)
    (valid : ∀ d∈a++u,d<10) (valid' : ∀ d∈b++v,d<10)
    (rev : (a++u).reverse=b++v)
    (eqn : 3*high (a++u)*high (b++v)+2=2*(10^a.length*10^u.length)^2)
    (hp : 3*high a*high b+2*10^a.length=2*(10^a.length)^2)
    (lp : 3*low a*low b+2=2*10^a.length)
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
      have ad := admissible_cut (toSeed h) a b u v (i+1) len tl (by omega) (by omega)
        (Nat.pow_le_pow_right (by decide) prefixLen) du dv rev eqn hp lp ax ax' by₀ by₁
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

end ReversalSixes.Deep

import TilingFilter
import TilingBounds

namespace ReversalSixes

def low (w : List ℕ) := Nat.ofDigits 10 w
def high (w : List ℕ) := low w.reverse

def digitsAt (u v : List ℕ) (k : ℕ) : Ends :=
  ⟨high (u.take k),high (v.take k),low (u.take k),low (v.take k)⟩

private theorem high_append (u v : List ℕ) : high (u++v) = high u * 10^v.length + high v := by
  simp only [high,low,List.reverse_append,Nat.ofDigits_append,List.length_reverse]; ring

private theorem high_lt (w : List ℕ) (hw : ∀ d∈w, d<10) : high w < 10^w.length := by
  simpa [high,low] using Nat.ofDigits_lt_base_pow_length (b:=10) (l:=w.reverse) (by decide)
    (fun d hd => hw d (List.mem_reverse.mp hd))

theorem step_digits (u v : List ℕ) (k : ℕ) (hu : k<u.length) (hv : k<v.length) :
    digitsAt u v (k+1) = appendDigits (digitsAt u v k) (10^k) u[k] v[k] := by
  have extend (l : List ℕ) (h : k<l.length) : high (l.take (k+1)) = 10*high (l.take k)+l[k] ∧ low (l.take (k+1))=low (l.take k)+10^k*l[k] := by
    rw [List.take_succ_eq_append_getElem h]
    constructor
    · rw [high_append]; simp [high,low,Nat.mul_comm]
    · simp only [low,Nat.ofDigits_append,List.length_take_of_le h.le,Nat.ofDigits_singleton]
  obtain ⟨hx,lx⟩ := extend u hu
  obtain ⟨hy,ly⟩ := extend v hv
  simp only [digitsAt,appendDigits,hx,lx,hy,ly]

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
theorem admissible_cut (s : Seed) (a b u v : List ℕ) (K : ℕ)
    (len : a.length=b.length) (tailLen : u.length=v.length) (fitsTail : K≤u.length)
    (hm : K ≤ a.length) (hD : 10^s.precision ≤ 10^a.length)
    (digitsU : ∀ d∈u, d<10) (digitsV : ∀ d∈v, d<10)
    (rev : (a++u).reverse = b++v)
    (eqn : 3*high (a++u)*high (b++v)+2=2*(10^a.length*10^u.length)^2)
    (hip : 3*high a*high b+2*10^a.length=2*(10^a.length)^2)
    (lop : 3*low a*low b+2=2*10^a.length)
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
      have bounds := high_sandwich (by positivity : 0<10^s.precision) hD (by positivity) (by positivity)
        left.1 right.1 zu zv hu hv eq' hip ax ax' by₀ by₁
      have rev₂ : (b++v).reverse = a++u := by rw [←rev,List.reverse_reverse]
      have el : 3*low (a++u)*low (b++v)+2 = 2*(10^a.length*10^(i+1)*10^(u.length-(i+1)))^2 := by
        simpa only [high,rev,rev₂,Nat.mul_right_comm 3] using eq'
      have div : 10^a.length*10^(i+1) ∣ 3*low (a++u)*low (b++v)+2 := by
        rw [el]; exact dvd_mul_of_dvd_right ((dvd_mul_right _ _).trans (dvd_pow_self _ (by decide : 2 ≠ 0))) _
      have localEq := (((left.2.mul_left 3).mul right.2).add_right 2).symm.trans (Nat.modEq_zero_iff_dvd.mpr div)
      have small := low_divisibility (by positivity) lop (pow_dvd_pow 10 (by omega)) localEq
      have da := am.of_dvd (pow_dvd_pow 10 ik); have db := bm.of_dvd (pow_dvd_pow 10 ik)
      have dv := (((db.mul_right (low (u.take (i+1)))).add (da.mul_right (low (v.take (i+1))))).mul_left 3).add_left 2
      have last := dv.symm.trans (Nat.modEq_zero_iff_dvd.mpr small)
      have fit : fits s (10*10^i) (digitsAt u v (i+1)) = true := by
        apply decide_eq_true
        rw [←Nat.pow_succ']; exact ⟨bounds.1,bounds.2,last⟩
      rw [step_digits u v i iu iv] at fit ⊢
      exact .extend (ih (by omega)) (digitsU _ (List.getElem_mem _)) (digitsV _ (List.getElem_mem _)) fit
  exact t K le_rfl
end ReversalSixes

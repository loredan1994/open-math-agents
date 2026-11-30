import DeepHeads
import DeepWord
import SmallCuts

namespace ReversalSixes
open Deep SmallCuts

private theorem next_prefix {w : List ℕ} (d : ℕ) (room : d+6≤w.length) (small : ∀ x∈w,x<10) :
    high (w.take (d+6)) % 1000000 = high ((w.drop d).take 6) := by
  let a := w.take d
  let u := (w.drop d).take 6
  have eq : w.take (d+6) = a++u := by simp only [a,u,List.take_add]
  have len : u.length=6 := by simp [u]; omega
  have hlt := Nat.ofDigits_lt_base_pow_length (b:=10) (l:=u.reverse) (by decide)
    (fun x hx => small x (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hx))))
  have val : high u < 1000000 := by simpa [high,low,len] using hlt
  rw [eq]; change (Nat.ofDigits 10 (a++u).reverse)%1000000=_
  rw [List.reverse_append,Nat.ofDigits_append,List.length_reverse,len]
  exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt val)

/-- A complete cut at any index must continue with one of the two allowed
    pairs. The large-cut test only reads a further 174 digits. -/
theorem any_complete_cut {s : List ℕ} {r : ℕ} {h : Head}
    (hr : 3≤r) (length : 302≤ s.length) (room : 6*r+6≤ s.length)
    (look : 29≤r → 6*r+174≤ s.length) (small : ∀ x∈s,x<10)
    (prod : 3*high s*low s+2=2*10^(2*s.length))
    (ph : Pure (r-3) h) (wc : digitsAt s s.reverse (6*r)=headEnds h)
    (lp : 3*h.revX*h.revY+2=2*10^(6*r))
    (hp : 3*h.x*h.y+2*10^(6*r)=2*(10^(6*r))^2)
    (seed : 29≤r → ∃ z, Pure 26 z ∧ digitsAt s s.reverse 174=headEnds z) :
    IsPurePair (digitsAt s s.reverse (6*r+6)) := by
  by_cases early : r<29
  · exact pure_after_small_complete hr early length small prod ph lp wc
  have late : 29≤r := by omega
  obtain ⟨z,hz,wz⟩ := seed late
  let a := s.take (6*r); let u := s.drop (6*r)
  let b := s.reverse.take (6*r); let v := s.reverse.drop (6*r)
  have hcut : 6*r≤ s.length := by omega
  have al : a.length=6*r := List.length_take_of_le hcut
  have bl : b.length=6*r := List.length_take_of_le (by simpa using hcut)
  have ul : u.length=s.length-6*r := List.length_drop
  have vl : v.length=s.length-6*r := by simp [v]
  have au : a++u=s := List.take_append_drop _ _
  have bv : b++v=s.reverse := List.take_append_drop _ _
  have cover := look late
  have pos : 174≤6*r := by omega
  have wx := congrArg Ends.x wc; have wy := congrArg Ends.y wc
  have wlx := congrArg Ends.revX wc; have wly := congrArg Ends.revY wc
  change high a=h.x at wx; change high b=h.y at wy
  change low a=h.revX at wlx; change low b=h.revY at wly
  have aform : a.take 174=s.take 174 := by simp only [a,List.take_take,Nat.min_eq_left pos]
  have bform : b.take 174=s.reverse.take 174 := by simp only [b,List.take_take,Nat.min_eq_left pos]
  have rev : (a++u).reverse=b++v := by rw [au,bv]
  have sm2 : ∀ x∈s.reverse,x<10 := fun x hh => small x (List.mem_reverse.mp hh)
  by_contra bad
  have defec : exceptional (digitsAt u v 6)=true := by
    unfold IsPurePair at bad
    change ¬ ((high (s.take (6*r+6)))%1000000,(high (s.reverse.take (6*r+6)))%1000000)∈_ at bad
    rw [next_prefix _ room small,next_prefix _ (by simpa using room) sm2] at bad
    apply decide_eq_true
    simpa only [digitsAt,List.mem_cons,List.not_mem_nil,or_false,not_or] using bad
  have eqpow : 10^a.length*10^u.length=10^s.length := by rw [al,ul,←pow_add,Nat.add_sub_of_le hcut]
  have tr := trace_of_exception z a b u v (by omega) (by omega) (by omega) (by omega)
    (au ▸ small) (bv ▸ sm2) rev (by
      rw [au,bv,eqpow,show high s.reverse=low s by simp [high],←pow_mul]; simpa [Nat.mul_comm 2] using prod)
    (by simpa only [al,wx,wy] using hp) (by simpa only [al,wlx,wly] using lp)
    (by rw [aform]; exact congrArg Ends.x wz) (by rw [bform]; exact congrArg Ends.y wz)
    (by rw [aform]; exact congrArg Ends.revX wz) (by rw [bform]; exact congrArg Ends.revY wz) defec
  exact no_exception_after_complete_cut hz tr

#print axioms any_complete_cut
end ReversalSixes

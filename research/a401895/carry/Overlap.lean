import WordBridge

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

#print axioms digit_one_word_bound_doubled
theorem admissible_length_after_overlap (n : ℕ) (h : 2040013 ≤ n)
    (ad : n % 297 ∈ ([0,66,165,264] : List ℕ)) : 2040060 ≤ n := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ad
  omega

#print axioms admissible_length_after_overlap
end SixesCarry

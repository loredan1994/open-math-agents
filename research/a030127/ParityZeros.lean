import ParityCriterion
namespace HannaSomos.ParityZeros
open HannaSomos.ParityAggregate HannaSomos.ParityDigits

/-- Number of zero digits in the ordinary unsigned binary representation
with no leading zeroes; zero is assigned zero for this counting convention. -/
def zeroDigits (n : ℕ) : ℕ := if n<2 then 0 else zeroDigits (n/2)+(1-n%2)
termination_by n
decreasing_by omega

theorem zero_children (d : ℕ) (hd : 0<d) :
    zeroDigits (2*d)=zeroDigits d+1 ∧ zeroDigits (2*d+1)=zeroDigits d := by
  constructor
  · rw [zeroDigits,if_neg (by omega)]
    simp [show 2*d/2=d by omega,show 2*d%2=0 by omega]
  · rw [zeroDigits,if_neg (by omega)]
    simp [show (2*d+1)/2=d by omega,show (2*d+1)%2=1 by omega]

theorem value (q : ℕ) (hq : 0<q) :
    1 + weight q + 2 + 2*(ones q : ZMod 4)=2*(zeroDigits q : ZMod 4) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases eq : q=1
    · subst q
      rw [ones,if_pos (by decide),zeroDigits,if_pos (by decide)];decide
    let p := q/2
    have hp : 0<p := by dsimp [p];omega
    have prev := ih p (by dsimp [p];omega) hp
    have ww := HannaSomos.ParityRootWeight.weight_twice p
    by_cases even : q%2=0
    · have e : q=2*p := by dsimp [p];omega
      rw [e,(weights p hp).1,(ones_children p hp).1,(zero_children p hp).1,Nat.cast_add,Nat.cast_one]
      have four : (4 : ZMod 4)=0 := by decide
      linear_combination prev-ww-four
    · have e : q=2*p+1 := by dsimp [p];omega
      rw [e,(weights p hp).2,(ones_children p hp).2,(zero_children p hp).2,Nat.cast_add,Nat.cast_one]
      linear_combination prev-ww

theorem coefficient (k : ℕ) (hk : 2 ≤ k) :
    1 + weight (4*k-1)+2+2*(ones (4*k-1) : ZMod 4)=2*(zeroDigits (k-1) : ZMod 4) := by
  rw [value _ (by omega),show 4*k-1=2*(2*(k-1)+1)+1 by omega,
    (zero_children _ (by omega)).2,(zero_children _ (by omega)).2]

theorem half_sum_odd {k : ℕ} (hk : 2 ≤ k) (odd : Odd (zeroDigits (k-1)))
    (u G : ℕ → ZMod 4) (u0 : u 0=0) (u1 : u 1= -1) (u2 : u 2= -2)
    (low : ∀ t, 3≤t → t≤8*k → u t=0)
    (G0 : G 0=0)
    (upper : ∀ s<8*k, u (8*k+s)=G s + G (s-1) + 2*G (s-2))
    (corr : ∀ s, 0<s → s<8*k → G s=u s-u (2*s)-2*u (2*s-1)) :
    (∑ j ∈ Finset.range (8*k), (u (j+1)+u (16*k-(j+1))+
          2*u (j+1)*u (16*k-(j+1)))) = 2 := by
  rw [HannaSomos.ParityCriterion.half_sum hk u G u0 u1 u2 low G0 upper corr,
    coefficient _ hk]
  obtain ⟨b, hb⟩ := odd
  rw [hb];push_cast
  have four : (4 : ZMod 4)=0 := by decide
  linear_combination (b : ZMod 4)*four

#print axioms half_sum_odd
#print axioms coefficient
end HannaSomos.ParityZeros

import ParityTail
namespace HannaSomos.ParityDigits
open HannaSomos.ParityTail

def ones (n : ℕ) : ℕ := if n<2 then 0 else ones (n/2)+n%2
termination_by n
decreasing_by omega

theorem ones_children (d : ℕ) (hd : 0<d) :
    ones (2*d)=ones d ∧ ones (2*d+1)=ones d+1 := by
  constructor
  · rw [ones,if_neg (by omega)]
    simp [show 2*d/2=d by omega,show 2*d%2=0 by omega]
  · rw [ones,if_neg (by omega)]
    simp [show (2*d+1)/2=d by omega,show (2*d+1)%2=1 by omega]

/-- A source at q contributes exactly once for each non-leading one in q. -/
theorem count {M q : ℕ} (hq : 1 ≤ q) (hm : q<M) (R : ℕ → ZMod 4)
    (sup : bounded M R)
    (rec : ∀ d, 0<d → R d=R (2*d)+R (2*d+1)+(if d=q then 2 else 0)) :
    tail M (fun d => R (2*d+1)) 1 = 2*(ones q : ZMod 4) := by
  let A := fun d => (ones d : ZMod 4)*R d
  have suppA : bounded M A := by intro i hi;simp [A,sup i hi]
  have point (d : ℕ) (hd : 1 ≤ d) : A d+R (2*d+1)=
      (A (2*d)+A (2*d+1))+(if d=q then 2*(ones q : ZMod 4) else 0) := by
    dsimp [A]
    rw [(ones_children d hd).1,(ones_children d hd).2,rec d hd,Nat.cast_add,Nat.cast_one]
    by_cases eq : d=q <;> simp [eq] <;> ring
  have eq := HannaSomos.ParityTail.congr (M:=M) point
  rw [add,add,children A suppA,delta hq hm,next A suppA 1] at eq
  have az : A 1=0 := by simp [A,show ones 1=0 by rw [ones, if_pos (by decide)]]
  rw [az,zero_add] at eq
  exact add_left_cancel eq

#print axioms count
end HannaSomos.ParityDigits

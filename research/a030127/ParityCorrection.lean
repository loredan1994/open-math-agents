import ParityDigits
namespace HannaSomos.ParityCorrection
open HannaSomos.ParityTail

private theorem shift (M : ℕ) (f : ℕ → ZMod 4) (a b : ℕ) :
    tail M (fun d => f (d+b)) a = tail M f (a+b) := by
  apply Finset.sum_congr rfl;intro i _; dsimp only;congr 1;omega

theorem total {M q : ℕ} (hq : 2 ≤ q) (hm : 2*q+1<M) (R T : ℕ → ZMod 4)
    (rSup : bounded M R) (tSup : bounded M T)
    (double : ∀ d, R d+R d=0)
    (rec : ∀ j, 0<j → T j=(R (2*j+1)+R (2*j+2))+
        (if j=q then 2 else 0)+(if j=2*q+1 then 2 else 0)) :
    tail M (fun d => (T (2*d)+T (2*d+1))+R (2*d+2)) 1+T 1 =
        tail M (fun d => R (2*d+1)) 1 := by
  let E := fun i => R (2*i)
  let O := fun i => R (2*i+1)
  have t2 := HannaSomos.ParityTail.congr (M:=M) (a:=2) (fun j hj => rec j (by omega))
  rw [add,add,delta hq (by omega),delta (by omega) hm] at t2
  have rSup' : bounded M (fun i => R (i+1)) := by intro i hi;apply rSup;omega
  have ch := children (fun i => R (i+1)) rSup' 2
  change tail M (fun d => R (2*d+1)+R (2*d+2)) 2 = _ at ch
  rw [shift] at ch
  rw [ch] at t2
  have t1 := rec 1 (by decide)
  simp only [show (1:ℕ)≠q by omega,show (1:ℕ)≠2*q+1 by omega,if_false,add_zero] at t1
  change T 1=R 3+R 4 at t1
  rw [add,children T tSup,t1,t2]
  have re : tail M (fun d => R (2*d+2)) 1=tail M E 2 := by
    change tail M (fun d => R (2*d+2)) 1 = tail M E (1+1)
    rw [←shift]
    apply HannaSomos.ParityTail.congr
    intro i hi;dsimp [E];congr 1
  rw [re]
  have r4 := next R rSup 4
  have cut := children R rSup 2
  change tail M (fun d => E d+O d) 2 = tail M R 4 at cut
  rw [add] at cut
  have oSup : bounded M O := by intro i hi;apply rSup;omega
  have o1 := next O oSup 1
  change tail M O 1 = R 3+tail M O 2 at o1
  change _=tail M O 1
  rw [o1]
  have ze : tail M E 2+tail M E 2=0 := by
    rw [←add]
    calc
      _ = tail M (fun _ => 0) 2 := HannaSomos.ParityTail.congr (fun i _ => double (2*i))
      _ = 0 := by simp [tail]
  have f : (4 : ZMod 4)=0 := by decide
  linear_combination -r4-cut+ze+f

#print axioms total
end HannaSomos.ParityCorrection

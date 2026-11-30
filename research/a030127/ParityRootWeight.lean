import ParityCorrection
namespace HannaSomos.ParityRootWeight
open HannaSomos.ParityTail HannaSomos.ParityAggregate

private theorem four : (4 : ZMod 4)=0 := by decide

theorem weight_twice (d : ℕ) : weight d * 2 = 2 := by
  unfold weight
  induction d.log2 with
  | zero => simp
  | succ i ih => rw [pow_succ];linear_combination -ih - four

theorem eval {M q : ℕ} (hq : 2 ≤ q) (hm : 2*q+1<M) (W C : ℕ → ZMod 4)
    (wSup : bounded M W) (cSup : bounded M C) (cTwo : ∀ i, C i+C i=0)
    (rec : ∀ d, 0<d → W d+W (2*d)+W (2*d+1)=
        (if d=q then 1 else 0)+(if d=2*q+1 then 2 else 0)+C d) :
    W 1=weight q+2+tail M C 1 := by
  let B := fun d => (if d=q then (1:ZMod 4) else 0)+(if d=2*q+1 then 2 else 0)+C d
  have sum := signed_sum W B (M:=M+1) (by omega) (fun d hi => wSup d (by omega)) rec
  simp only [Nat.add_one_sub_one] at sum
  have tailForm : W 1 = tail M (fun d => weight d*B d) 1 := by
    simpa [tail,Nat.add_comm 1] using sum
  have terms (i : ℕ) : weight i*B i=(if i=q then weight q else 0)+
      (if i=2*q+1 then 2 else 0)+C i := by
    have weightC : weight i*C i=C i := by
      have v := cTwo i
      unfold weight
      induction i.log2 with
      | zero => simp
      | succ d ih => rw [pow_succ];linear_combination -ih-v
    dsimp [B]
    rw [mul_add,mul_add,weightC]
    by_cases e1 : i=q <;> by_cases e2 : i=2*q+1 <;> simp [e1,e2,weight_twice,show 2*q+1≠q by omega]
  rw [tailForm,HannaSomos.ParityTail.congr (fun i _ => terms i),add,add,delta (by omega) (by omega),
    delta (by omega) hm]

#print axioms eval
end HannaSomos.ParityRootWeight

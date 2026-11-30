import ParityAggregate
namespace HannaSomos.ParityTail

def tail (M : ℕ) (f : ℕ → ZMod 4) (a : ℕ) := ∑ i ∈ Finset.range M, f (a+i)
def bounded (M : ℕ) (f : ℕ → ZMod 4) := ∀ i, M ≤ i → f i=0

theorem add (M : ℕ) (f g : ℕ → ZMod 4) (a : ℕ) :
    tail M (fun i => f i+g i) a=tail M f a+tail M g a := by simp [tail,Finset.sum_add_distrib]
theorem smul (M : ℕ) (c : ZMod 4) (f : ℕ → ZMod 4) (a : ℕ) :
    tail M (fun i => c*f i) a=c*tail M f a := by simp [tail,Finset.mul_sum]
theorem congr {M a : ℕ} {f g : ℕ → ZMod 4} (eq : ∀ i, a ≤ i → f i=g i) :
    tail M f a=tail M g a := by
  apply Finset.sum_congr rfl; intro i _; apply eq;omega

theorem next {M : ℕ} (f : ℕ → ZMod 4) (sup : bounded M f) (a : ℕ) :
    tail M f a=f a+tail M f (a+1) := by
  have e := Finset.sum_range_succ' (fun i => f (a+i)) M
  rw [Finset.sum_range_succ, sup (a+M) (by omega),add_zero] at e
  unfold tail
  simp only [Nat.add_comm a 0,Nat.zero_add] at e
  rw [e]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _;congr 1;omega

private theorem pairs (f : ℕ → ZMod 4) (k : ℕ) :
    ∑ j ∈ Finset.range (2*k), f j = ∑ j ∈ Finset.range k, (f (2*j) + f (2*j+1)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [show 2*(k+1) = 2*k+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]; ac_rfl

theorem children {M : ℕ} (f : ℕ → ZMod 4) (sup : bounded M f) (a : ℕ) :
    tail M (fun i => f (2*i)+f (2*i+1)) a=tail M f (2*a) := by
  have cut : (∑ j ∈ Finset.range (2*M), f (2*a+j))=tail M f (2*a) := by
    rw [two_mul M,Finset.sum_range_add]
    have z (j : ℕ) : f (2*a+(M+j))=0 := sup _ (by omega)
    simp [tail,z]
  rw [←cut,pairs]
  unfold tail
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [show 2*(a+i)=2*a+2*i by omega,show 2*a+2*i+1=2*a+(2*i+1) by omega]

theorem delta {M q a : ℕ} (hqa : a ≤ q) (hqM : q < M) (v : ZMod 4) :
    tail M (fun i => if i=q then v else 0) a=v := by
  have key (i : ℕ) : (if a+i=q then v else 0) = (if i=q-a then v else 0) := by
    split_ifs <;> first | omega | rfl
  simp only [tail,key]
  simp [show q-a<M by omega]
end HannaSomos.ParityTail

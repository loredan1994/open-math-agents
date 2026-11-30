import SecondBlock

namespace HannaSomos.Second

private theorem shiftEnds (h : ℕ) (X : ℕ → ZMod 3) :
    (∑ j ∈ Finset.range h, X (j+1)) = ∑ j ∈ Finset.range h, X j + (X h-X 0) := by
  have ha := Finset.sum_range_succ' X h
  rw [Finset.sum_range_succ] at ha
  linear_combination -ha

/-- The second test T-2L of ordinarybob has no internal tail sum left
modulo 3 for odd orders n=2h+1, h=2 (mod 3). Here z is the previous term. -/
theorem tail_residue {h : ℕ} (hh : 2≤h) (tail front : ℕ → ZMod 3)
    (mid : ∀ i≤h, front i=phase i) (next : front (h+1)=phase (h+1)-1)
    (end0 : tail h=phase h) (end1 : tail (h-1)=phase (h+1)-1) (end2 : tail (h-2)=phase h)
    (prev : tail 0=∑ j ∈ Finset.range h,tail (j+1)*front j) :
    (∑ j ∈ Finset.range (h-1),tail j*front (j+3)) -
      2*(∑ j ∈ Finset.range h,tail j*front (j+1)) = -tail 0 := by
  let X := fun i => tail i*phase (i+1)
  have main : (∑ j ∈ Finset.range h,tail j*front (j+1))=∑ j ∈ Finset.range h,X j := by
    apply Finset.sum_congr rfl
    intro j hj; have := Finset.mem_range.mp hj
    simp [X,mid (j+1) (by omega)]
  have prev' : tail 0=(∑ j ∈ Finset.range h,X j) + tail h*phase (h+1) := by
    calc
      _ = ∑ j ∈ Finset.range h,X (j+1) := by
        rw [prev]; apply Finset.sum_congr rfl
        intro j hj; have := Finset.mem_range.mp hj
        rw [mid j (by omega)]; simp [X]
      _ = _ := by rw [shiftEnds]; simp [X,phase]
  have delta : (∑ j ∈ Finset.range (h-1),tail j*front (j+3)) =
      (∑ j ∈ Finset.range h,X j) - tail (h-1)*phase h - tail (h-2) := by
    obtain ⟨k,rfl⟩ : ∃ k,h=k+2 := ⟨h-2,by omega⟩
    simp only [Nat.add_succ_sub_one,Nat.add_sub_cancel]
    rw [Finset.sum_range_succ (n:=k) (f:=fun j => tail j*front (j+3)),
      Finset.sum_range_succ (n:=k+1) X, Finset.sum_range_succ (n:=k) X]
    have eq : (∑ j ∈ Finset.range k,tail j*front (j+3))=∑ j ∈ Finset.range k,X j := by
      apply Finset.sum_congr rfl; intro j hj; have := Finset.mem_range.mp hj
      rw [mid _ (by omega)]
      simp [X,show j+3=(j+1)+2 by omega]
    rw [eq,show k+3=(k+2)+1 by omega,next]
    simp only [X,show k+2+1=(k+1)+2 by omega,phase_two]
    ring
  rw [delta,main,prev',end0,end1,end2]
  ring

/-- If both possible first nonintegral terms are integral, the residue of
the last term of the preceding integral block must vanish. -/
theorem odd_second_obstruction {h n : ℕ} (hh : 4≤h) (ord : n=2*h+1) (res : (h : ZMod 3) = -1)
    (s : ℕ → ZMod 3) (init : ∀ i<n,s i=1) (rec : Rec s n h) : s (2*n-1)=0 := by
  obtain ⟨mid,nxt,nxt2⟩ := odd_front hh ord res s init rec
  let tail := fun j => s (2*n-1-j)
  let front := fun j => s (n+j)
  have end0 : tail h=phase h := by dsimp [tail]; rw [show 2*n-1-h=n+h by omega,mid _ le_rfl]
  have end1 : tail (h-1)=phase (h+1)-1 := by dsimp [tail]; rwa [show 2*n-1-(h-1)=n+(h+1) by omega]
  have end2 : tail (h-2)=phase h := by dsimp [tail]; rwa [show 2*n-1-(h-2)=n+(h+2) by omega]
  have prev : tail 0=∑ j ∈ Finset.range h,tail (j+1)*front j := by
    have eq := rec (2*n-1) (by omega) (by omega)
    rw [init (2*n-1-n) (by omega),mul_one] at eq
    simpa only [tail,front,Nat.sub_zero,show ∀j:ℕ,2*n-1-n+(j+1)=n+j by intro;omega] using eq
  have residue := tail_residue (by omega : 2≤h) tail front mid nxt end0 end1 end2 prev
  have f0 : s n=(-1:ZMod 3) := by simpa [phase] using mid 0 (by omega)
  have f1 : s (n+1)=0 := by simpa [phase] using mid 1 (by omega)
  have f2 : s (n+2)=(-1:ZMod 3) := by simpa [phase] using mid 2 (by omega)
  have L : s (2*n)*(-1)=∑ j ∈ Finset.range h,tail j*front (j+1) := by
    have eq := rec (2*n) (by omega) (by omega)
    rw [show 2*n-n=n by omega,f0] at eq
    rw [eq]
    apply Finset.sum_congr rfl
    intro j hj
    change s (2*n-(j+1))*_ = s (2*n-1-j)*_
    rw [show 2*n-(j+1)=2*n-1-j by omega]
  have T : (0:ZMod 3) = (∑ j ∈ Finset.range (h-1),tail j*front (j+3)) + s (2*n)*(-1) := by
    have eq := rec (2*n+1) (by omega) (by omega)
    rw [show 2*n+1-n=n+1 by omega,f1,mul_zero,show h=(h-1)+1 by omega,Finset.sum_range_succ'] at eq
    simpa only [tail,front,show 2*n+1-(0+1)=2*n by omega,
      show n+1+(0+1)=n+2 by omega,f2,
      show ∀j:ℕ,2*n+1-(j+1+1)=2*n-1-j by intro;omega,
      show ∀j:ℕ,n+1+(j+1+1)=n+(j+3) by intro;omega] using eq
  have mod : (3:ZMod 3)=0 := by decide
  change tail 0=0
  linear_combination residue + T - 2*L - s (2*n)*mod

#print axioms odd_second_obstruction
end HannaSomos.Second

import Mathlib

/-! An odd-order calculation at Hanna's second possible denominator.
The initial geometric block is used by Hernandez Juan (2026). -/
namespace HannaSomos.Second

def phase (j : ℕ) : ZMod 3 := if j%2=0 then -1 else 0

@[simp] theorem phase_two (j : ℕ) : phase (j+2)=phase j := by simp [phase]

theorem phase_succ (j : ℕ) : phase (j+1)=2*phase j-1 := by
  dsimp [phase]
  split_ifs <;> first | omega | decide

def window (s : ℕ → ZMod 3) (n h t : ℕ) :=
  ∑ j ∈ Finset.range h, s (n+t-(j+1))

def Rec (s : ℕ → ZMod 3) (n h : ℕ) := ∀ m, n ≤ m → m ≤ 2*n+1 →
  s m * s (m-n) = ∑ j ∈ Finset.range h, s (m-(j+1))*s (m-n+(j+1))

private theorem rolling (s : ℕ → ZMod 3) (n h t : ℕ) (hh : 0<h) :
    window s n h (t+1) = window s n h t + s (n+t) - s (n+t-h) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
  unfold window
  rw [Finset.sum_range_succ',Finset.sum_range_succ (f:=fun j => s (n+t-(j+1)))]
  simp only [show ∀j:ℕ,n+(t+1)-(j+1+1)=n+t-(j+1) by intro; omega,
    show n+(t+1)-(0+1)=n+t by omega]
  ring

theorem odd_front {h n : ℕ} (hh : 4≤h) (ord : n=2*h+1) (res : (h : ZMod 3) = -1)
    (s : ℕ → ZMod 3) (init : ∀ i<n,s i=1) (rec : Rec s n h) :
    (∀ t ≤ h, s (n+t)=phase t) ∧
    s (n+(h+1))=phase (h+1)-1 ∧ s (n+(h+2))=phase h := by
  have eqn (t : ℕ) (ht : t<n) :
      s (n+t) = ∑ j ∈ Finset.range h, s (n+t-(j+1))*s (t+(j+1)) := by
    have eq := rec (n+t) (by omega) (by omega)
    simpa only [show n+t-n=t by omega,init t ht,mul_one] using eq
  have lin (t : ℕ) (ht : t≤h) : s (n+t)=window s n h t := by
    rw [eqn _ (by omega),window]
    apply Finset.sum_congr rfl
    intro j hj; have := Finset.mem_range.mp hj
    rw [init (t+(j+1)) (by omega),mul_one]
  have mid (t : ℕ) : t ≤ h → s (n+t)=phase t := by
    induction t with
    | zero =>
      intro _
      rw [lin 0 (by omega),window]
      calc
        _ = ∑ _j ∈ Finset.range h, (1 : ZMod 3) := by
          apply Finset.sum_congr rfl
          intro j hj; have := Finset.mem_range.mp hj; apply init; omega
        _ = _ := by simpa [phase] using res
    | succ t ih =>
      intro ht
      rw [lin _ ht,rolling _ _ _ _ (by omega),←lin t (by omega),
        init (n+t-h) (by omega),ih (by omega),phase_succ]
      ring
  refine ⟨mid,?_⟩
  have f0 : s n=(-1 : ZMod 3) := by simpa [phase] using mid 0 (by omega)
  have f1 : s (n+1)=0 := by simpa [phase] using mid 1 (by omega)
  have f2 : s (n+2)=(-1 : ZMod 3) := by simpa [phase] using mid 2 (by omega)
  have f3 : s (n+3)=0 := by simpa [phase] using mid 3 (by omega)
  have l1 : s (n+(h+1))=window s n h (h+1) := by
    rw [eqn _ (by omega),window]
    apply Finset.sum_congr rfl
    intro j hj; have := Finset.mem_range.mp hj
    by_cases hj' : j+1=h
    · rw [hj',show n+(h+1)-h=n+1 by omega,f1,zero_mul]
    · rw [init (h+1+(j+1)) (by omega),mul_one]
  have b1 : s (n+(h+1))=phase (h+1)-1 := by
    rw [l1,rolling _ _ _ _ (by omega),←lin h le_rfl,mid h le_rfl,
      show n+h-h=n by omega,f0,phase_succ]
    generalize phase h=x; fin_cases x <;> decide
  refine ⟨b1,?_⟩
  have l2 : s (n+(h+2))=window s n h (h+2)+1 := by
    rw [eqn _ (by omega),window]
    obtain ⟨k,he⟩ : ∃ k, h=k+1 := ⟨h-1,by omega⟩
    rw [he,Finset.sum_range_succ,Finset.sum_range_succ]
    have hs : ∀ j<k, s (n+(k+1+2)-(j+1))*s (k+1+2+(j+1))=s (n+(k+1+2)-(j+1)) := by
      intro j hj
      by_cases edge : j+2=k+1
      · rw [show n+(k+1+2)-(j+1)=n+3 by omega,f3,zero_mul]
      · rw [init (k+1+2+(j+1)) (by omega),mul_one]
    rw [Finset.sum_congr rfl (fun j hj => hs j (Finset.mem_range.mp hj)),
      show n+(k+1+2)-(k+1)=n+2 by omega,
      show k+1+2+(k+1)=n+1 by omega,f1,f2]
    ring
  rw [l2,show h+2=(h+1)+1 by omega,rolling _ _ _ _ (by omega),←l1,b1,
    show n+(h+1)-h=n+1 by omega,f1,phase_succ]
  have mod : (3 : ZMod 3)=0 := by decide
  linear_combination (phase h-1)*mod

end HannaSomos.Second

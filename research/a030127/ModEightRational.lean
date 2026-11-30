import Parity
import ParityNormalize
namespace HannaSomos.ModEightRational

private theorem shift {R : Type*} [AddCommMonoid R] (h : ℕ) (f : ℕ → R) :
    ∑ j ∈ Finset.Icc 1 h, f j = ∑ i ∈ Finset.range h, f (i+1) := by
  have e : Finset.Icc 1 h = Finset.Ico 1 (h+1) := by ext; simp
  rw [e,Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

/-- Extract the normalized block, together with the exact rational identity
for its halved numerator, directly from the registered recurrence. -/
theorem rational_block {n k : ℕ} {S : ℕ → ℚ} (hk : 0 < k) (order : n=16*k)
    (init : ∀ i, i < n → S i=1)
    (rec : ∀ m, n ≤ m → S m=(∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j))/S (m-n)) :
    ∃ (u G : ℕ → ZMod 4) (T : ℤ),
      u 0=0 ∧ u 1= -1 ∧ u 2= -2 ∧ (∀ i, 3 ≤ i → i ≤ 8*k → u i=0) ∧ G 0=0 ∧
      (∀ s < 8*k, u (8*k+s)=G s+G (s-1)+2*G (s-2)) ∧
      (∀ s, 0 < s → s < 8*k → G s=u s-u (2*s)-2*u (2*s-1)) ∧
      S (2*n)*(8*(k:ℚ))=8*(k:ℚ)+2*(T:ℚ) ∧
      (T : ZMod 4)=∑ j ∈ Finset.range (8*k),
        (u (j+1)+u (16*k-(j+1))+2*u (j+1)*u (16*k-(j+1))) := by
  have hn : 8 ≤ n := by omega
  have hh : n/2=8*k := by omega
  have witness (i : ℕ) : ∃ z : ℤ, i < 2*n → S i=z := by
    by_cases hi : i < 2*n
    · obtain ⟨z,hz⟩ := Common.integral_before hn init rec i hi
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun a => (hi a).elim⟩
  choose b hb using witness
  have seeded (i : ℕ) (hi : i < n) : b i=1 := by
    exact_mod_cast ((hb i (by omega)).symm.trans (init i hi))
  have dyn (m : ℕ) (lo : n ≤ m) (hi : m < 2*n) :
      b m=∑ j ∈ Finset.Icc 1 (n/2),b (m-j)*b (m-n+j) := by
    have e := rec m lo
    rw [hb m hi,init _ (by omega : m-n < n),div_one] at e
    have f : (b m : ℚ)=∑ j ∈ Finset.Icc 1 (n/2),(b (m-j):ℚ)*(b (m-n+j):ℚ) := by
      rw [e]
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hj
      rw [hb _ (by omega : m-j < 2*n),hb _ (by omega : m-n+j < 2*n)]
    exact_mod_cast f
  let s := fun i => (b i : ZMod 2)
  have parity := Parity.even_prefix hn (show Even (n/2) from ⟨4*k,by omega⟩) s
    (fun i hi => by simp [s,seeded i hi]) (fun m lo hi => by
      simpa [s] using congrArg (Int.castRingHom (ZMod 2)) (dyn m lo hi))
  let c := fun i => b (n+i)-1
  let v := fun i => if i=0 then 0 else c i/2
  let u := fun i => (v i : ZMod 4)
  let G := fun s => if s=0 then 0 else u s-u (2*s)-2*u (2*s-1)
  have odd (i : ℕ) (lo : 0 < i) (hi : i < n) : c i=2*v i := by
    have p := parity (n+i) (by omega)
    rw [if_neg (by omega : n+i≠n)] at p
    have eq : ((c i:ℤ):ZMod 2)=0 := by simpa [c, s] using (sub_eq_zero.mpr p)
    have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd (c i) 2).mp eq
    simp only [v,if_neg (by omega : i≠0)]
    omega
  have nrep : 2*(8*k)=n := by omega
  have norm := ParityNormalize.normalized hk b c v
    (fun i hi => seeded i (by omega))
    (fun i => by simp [nrep,c])
    (fun t ht => by
      rw [nrep]
      have a := dyn (n+t) (by omega) (by omega)
      simpa only [shift,hh,Nat.add_sub_cancel_left] using a)
    (by simp [v]) (fun i lo hi => odd i lo (by omega))
  obtain ⟨u0,u1,u2,low,upper⟩ := norm
  let T := ∑ j ∈ Finset.range (8*k), (v (j+1)+v (n-(j+1))+2*v (j+1)*v (n-(j+1)))
  refine ⟨u,G,T,u0,u1,u2,low,by simp [G],upper,fun s lo _ => if_neg (by omega),?_,?_⟩
  · have first : S n=8*(k:ℚ) := by
      rw [rec n le_rfl,Nat.sub_self,init _ (by omega),div_one,shift]
      calc
        _ = ∑ _i ∈ Finset.range (n/2),(1:ℚ) := by
          apply Finset.sum_congr rfl
          intro i hi
          have := Finset.mem_range.mp hi
          rw [init _ (by omega : n-(i+1) < n),init _ (by omega : 0+(i+1) < n),one_mul]
        _ = _ := by simp [hh]
    have last := (eq_div_iff (ne_of_gt (Common.positive hn init rec (2*n-n)))).mp (rec (2*n) (by omega))
    rw [show 2*n-n=n by omega, first,shift,hh] at last
    rw [last]
    let V := fun i => (v i : ℚ)
    have val (i : ℕ) (lo : 0 < i) (hi : i < n) : S (n+i)=1+2*V i := by
      rw [hb _ (by omega)]
      have a := odd i lo hi
      dsimp [c] at a
      dsimp [V]
      exact_mod_cast (show b (n+i)=1+2*v i by omega)
    calc
      _ = ∑ j ∈ Finset.range (8*k),(1+2*(V (j+1)+V (n-(j+1))+2*V (j+1)*V (n-(j+1)))) := by
        apply Finset.sum_congr rfl
        intro j hj
        have := Finset.mem_range.mp hj
        rw [show 2*n-(j+1)=n+(n-(j+1)) by omega,val _ (by omega) (by omega),val _ (by omega) (by omega)]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum]
        simp [T,V]
  · simp [T,u,order]

/-- A residue of 2 for the halved numerator forces first failure at 2n. -/
theorem first_of_half_two {n k : ℕ} {S : ℕ → ℚ} (hk : 0 < k) (order : n=16*k)
    (init : ∀ i, i < n → S i=1)
    (rec : ∀ m, n ≤ m → S m=(∑ j ∈ Finset.Icc 1 (n/2), S (m-j)*S (m-n+j))/S (m-n))
    (crit : ∀ u G : ℕ → ZMod 4, u 0=0 → u 1= -1 → u 2= -2 →
      (∀ i, 3 ≤ i → i ≤ 8*k → u i=0) → G 0=0 →
      (∀ s < 8*k, u (8*k+s)=G s+G (s-1)+2*G (s-2)) →
      (∀ s, 0 < s → s < 8*k → G s=u s-u (2*s)-2*u (2*s-1)) →
      (∑ j ∈ Finset.range (8*k),(u (j+1)+u (16*k-(j+1))+2*u (j+1)*u (16*k-(j+1))))=2) :
    (¬ ∃ z : ℤ, S (2*n)=z) ∧ (∀ i, i < 2*n → ∃ z : ℤ, S i=z) := by
  obtain ⟨u,G,T,h0,h1,h2,low,z,up,cs,eq,v⟩ := rational_block hk order init rec
  rw [crit u G h0 h1 h2 low z up cs] at v
  refine ⟨?_,Common.integral_before (by omega) init rec⟩
  rintro ⟨a,ha⟩
  rw [ha] at eq
  have iEq : a*(8*(k:ℤ))=8*(k:ℤ)+2*T := by exact_mod_cast eq
  have Tval : T=4*((k:ℤ)*a-(k:ℤ)) := by linarith
  rw [Tval,Int.cast_mul,show ((4:ℤ):ZMod 4)=0 by decide,zero_mul] at v
  revert v
  decide

#print axioms rational_block
#print axioms first_of_half_two
end HannaSomos.ModEightRational

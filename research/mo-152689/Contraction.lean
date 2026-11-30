import Unconditional

namespace SquareAverages

theorem block_add (a : ℕ → ℤ) (s m n : ℕ) :
    block a s (m+n) = block a s m + block a (s+m) n := by
  simp [block, Finset.sum_range_add, Nat.add_assoc]

theorem block_slide (a : ℕ → ℤ) (s r : ℕ) :
    block a (s+1) r - block a s r = a (s+r) - a s := by
  have h := block_add a s 1 r
  rw [Nat.add_comm 1 r, block_add a s r 1] at h
  simp only [block, Finset.sum_range_one, Nat.add_zero] at h ⊢
  omega

theorem stitch (a b : ℕ → ℤ) (s r : ℕ)
    (hb : ∀ j, block a (s+j*r) r = (r:ℤ)*b j) (j k : ℕ) :
    block a (s+j*r) (k*r) = (r:ℤ)*block b j k := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [Nat.succ_mul, block_add, ih, show s+j*r+k*r = s+(j+k)*r by ring, hb]
    simp [block,Finset.sum_range_succ,mul_add]

theorem contract {a : ℕ → ℤ} {p r L K : ℕ} (hp : 0<p) (hr : 0<r) (hL : 0<L)
    (per : ∀ i, a (i+p*r)=a i) (good : Good K a) (large : L*r ≤ K)
    (rigid : ∀ b : ℕ → ℤ, (∀ j, b (j+p)=b j) → Good L b → ∀ j, b j = b 0) :
    ∀ s, a (s+r) = a s := by
  have scale (s : ℕ) : block a s (p*r) = (p:ℤ)*block a s r := by
    let b := fun j : ℕ => block a (s+j*r) r / (r:ℤ)
    have hb (j : ℕ) : block a (s+j*r) r = (r:ℤ)*b j := by
      have rle : r ≤ L*r := by nlinarith
      obtain ⟨m,hm⟩ := good (s+j*r) r hr (rle.trans large)
      change block a (s+j*r) r = (r:ℤ)*(block a (s+j*r) r / (r:ℤ))
      exact (Int.mul_ediv_cancel' (show (r:ℤ) ∣ block a (s+j*r) r from ⟨m^2,hm⟩)).symm
    have bp (j : ℕ) : b (j+p) = b j := by
      unfold b block
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      convert per (s+j*r+i) using 2 <;> ring
    have bg : Good L b := by
      intro j k hk hkl
      obtain ⟨m,hm⟩ := good (s+j*r) (k*r) (Nat.mul_pos hk hr) ((Nat.mul_le_mul_right r hkl).trans large)
      refine ⟨m, ?_⟩
      have joined := stitch a b s r hb j k
      change block a (s+j*r) (k*r) = _ at hm
      rw [joined, Nat.cast_mul] at hm
      change block b j k = _
      apply mul_left_cancel₀ (by exact_mod_cast Nat.ne_of_gt hr : (r:ℤ) ≠ 0)
      linear_combination hm
    have bc := rigid b bp bg
    have stitched := stitch a b s r hb 0 p
    simp only [Nat.zero_mul,Nat.add_zero] at stitched
    have first : block a s r = (r:ℤ)*b 0 := by simpa using hb 0
    have total : block b 0 p = (p:ℤ)*b 0 := by
      unfold block
      calc
        _ = ∑ _i ∈ Finset.range p, b 0 := Finset.sum_congr rfl (fun i _ => bc (0+i))
        _ = _ := by simp
    rw [stitched,first,total]
    ring
  intro s
  have a1 := scale (s+1)
  have a0 := scale s
  have hbig := block_slide a s (p*r)
  rw [per, sub_self, a1, a0] at hbig
  have eqb : block a (s+1) r = block a s r := by
    apply mul_left_cancel₀ (by exact_mod_cast Nat.ne_of_gt hp : (p:ℤ) ≠ 0)
    linarith
  have sm := block_slide a s r
  rw [eqb,sub_self] at sm
  omega

theorem smooth_period (B d : ℕ) (hd : 0 < d)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ d → p ≤ B) (a : ℕ → ℤ)
    (per : ∀ j, a (j+d) = a j) (good : Good (cutoff B*d) a) : ∀ j, a j = a 0 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases one : d = 1
    · subst d
      intro j
      induction j with
      | zero => rfl
      | succ j hj => exact (per j).trans hj
    let p := d.minFac
    have prime : p.Prime := Nat.minFac_prime one
    have divides : p ∣ d := Nat.minFac_dvd d
    obtain ⟨r, de⟩ := divides
    have hr : 0 < r := by by_contra! hr; interval_cases r; simp_all
    have small : r < d := by rw [de]; nlinarith [prime.two_le]
    have pB := smooth p prime ⟨r,de⟩
    have mono : cutoff p ≤ cutoff B := by unfold cutoff; gcongr
    have cutpos : 0 < cutoff p := by unfold cutoff; positivity
    have reduced : ∀ i, a (i+r) = a i := by
      apply contract prime.pos hr cutpos (by simpa only [← de] using per) good
      · exact Nat.mul_le_mul mono (Nat.le_of_lt small)
      · intro b hb gb
        exact periodic_unconditional prime.pos hb gb
    apply ih r small hr (fun q hq hqr => smooth q hq (hqr.trans (by rw [de]; exact dvd_mul_left _ _))) reduced
    intro n k hk hkl
    exact good n k hk (hkl.trans (Nat.mul_le_mul_left _ small.le))

#print axioms contract
#print axioms smooth_period
end SquareAverages

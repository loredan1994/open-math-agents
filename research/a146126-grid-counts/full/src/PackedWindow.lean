import BoardCoefficient

namespace GridPacked

/-- Base-16 packing, least significant lane first. -/
def encode : (k : ℕ) → (Fin k → ℕ) → ℕ
  | 0,_ => 0
  | k+1,f => f 0 + 16 * encode k (fun j => f j.succ)

theorem encode_add (k) (f g : Fin k → ℕ) :
    encode k (fun i => f i + g i) = encode k f + encode k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [encode,ih]; omega

theorem encode_mono {k} {f g : Fin k → ℕ} (h : ∀ i, f i ≤ g i) : encode k f ≤ encode k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have := ih (f := fun i => f i.succ) (g := fun i => g i.succ) (fun i => h i.succ)
    simp only [encode]
    have := h 0
    omega

theorem encode_sub {k} {w s : Fin k → ℕ} (h : ∀ i, w i ≤ s i) :
    encode k (fun i => s i-w i) = encode k s-encode k w := by
  have h' := encode_add k (fun i => s i-w i) w
  rw [show (fun i => (s i-w i) + w i) = s from funext (fun i => Nat.sub_add_cancel (h i))] at h'
  omega

theorem encode_digit (k) (f : Fin k → ℕ) (h : ∀ i, f i < 16) (i : Fin k) :
    (encode k f >>> (4*i.val)) % 16 = f i := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [encode,Nat.mod_eq_of_lt (h 0)]
    · have tail := ih (fun u => f u.succ) (fun u => h u.succ) j
      rw [show 4*j.succ.val = 4+4*j.val by simp [Fin.val_succ]; omega,Nat.shiftRight_add]
      have drop : encode (k+1) f >>> 4 = encode k (fun u => f u.succ) := by
        rw [Nat.shiftRight_eq_div_pow]; simp only [encode]; have := h 0; omega
      rw [drop]; exact tail

theorem split_or (a b A B : ℕ) (ha : a < 16) (hb : b < 16) :
    ((a+16*A) ||| (b+16*B)) = (a ||| b) + 16 * (A ||| B) := by
  have mod := @Nat.or_mod_two_pow (a+16*A) (b+16*B) 4
  have div := @Nat.or_div_two_pow (a+16*A) (b+16*B) 4
  norm_num at mod div
  rw [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at mod
  rw [show (a+16*A)/16 = A by omega,show (b+16*B)/16 = B by omega] at div
  omega

theorem split_and (a b A B : ℕ) (ha : a < 16) (hb : b < 16) :
    ((a+16*A) &&& (b+16*B)) = (a &&& b) + 16 * (A &&& B) := by
  have mod := @Nat.and_mod_two_pow (a+16*A) (b+16*B) 4
  have div := @Nat.and_div_two_pow (a+16*A) (b+16*B) 4
  norm_num at mod div
  rw [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at mod
  rw [show (a+16*A)/16 = A by omega,show (b+16*B)/16 = B by omega] at div
  omega

theorem encode_or (k) (f g : Fin k → ℕ) (hf : ∀ i, f i < 16) (hg : ∀ i, g i < 16) :
    (encode k f ||| encode k g) = encode k (fun i => f i ||| g i) := by
  induction k with
  | zero => simp [encode]
  | succ k ih =>
    simp only [encode, split_or _ _ _ _ (hf 0) (hg 0),
      ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hf i.succ) (fun i => hg i.succ)]

theorem encode_and (k) (f g : Fin k → ℕ) (hf : ∀ i, f i < 16) (hg : ∀ i, g i < 16) :
    (encode k f &&& encode k g) = encode k (fun i => f i &&& g i) := by
  induction k with
  | zero => simp [encode]
  | succ k ih =>
    simp only [encode, split_and _ _ _ _ (hf 0) (hg 0),
      ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hf i.succ) (fun i => hg i.succ)]

theorem encode_inj (k) {f g : Fin k → ℕ} (hf : ∀ i, f i < 16) (hg : ∀ i, g i < 16) :
    encode k f = encode k g ↔ ∀ i, f i = g i := by
  constructor
  · intro h i
    rw [←encode_digit k f hf i,h,encode_digit k g hg i]
  · intro h
    rw [funext h]

theorem lane_or {a : ℕ} (ha : a < 8) : (a ||| 8) = a + 8 := by
  interval_cases a <;> decide

theorem lane_guard {a b : ℕ} (ha : a < 8) (hb : b < 8) :
    ((a+8-b) &&& 8) = 8 ↔ b ≤ a := by
  interval_cases a <;> interval_cases b <;> decide

theorem guard (k) (w s : Fin k → ℕ) (hw : ∀ i, w i < 8) (hs : ∀ i, s i < 8) :
    (((encode k s ||| encode k (fun _ => 8)) - encode k w) &&& encode k (fun _ => 8)) =
      encode k (fun _ => 8) ↔ ∀ i, w i ≤ s i := by
  let full := fun i => s i + 8
  let diff := fun i => full i - w i
  have setbits : (fun i => s i ||| 8) = full := funext fun i => lane_or (hs i)
  have noBorrow : ∀ i, w i ≤ full i := by intro i; dsimp [full]; have := hw i; omega
  have dlt : ∀ i, diff i < 16 := by intro i; dsimp [diff,full]; have := hs i; omega
  rw [encode_or k s (fun _ => 8) (fun i => by have := hs i; omega) (fun _ => by decide),
    setbits,←encode_sub noBorrow,encode_and k diff (fun _ => 8) dlt (fun _ => by decide),
    encode_inj k (fun _ => lt_of_le_of_lt Nat.and_le_right (by decide : 8 < 16)) (fun _ => by decide)]
  exact forall_congr' (fun i => lane_guard (hs i) (hw i))

abbrev Axis := GridBoardCoefficient.Axis

def coord (j : Fin 9) : Axis := finProdFinEquiv.symm j

noncomputable def pack (w : Axis →₀ ℕ) := encode 9 (fun j => w (coord j))

theorem pack_digit {w : Axis →₀ ℕ} (hw : ∀ i, w i < 16) (j : Fin 9) :
    (pack w >>> (4*j.val)) % 16 = w (coord j) := encode_digit _ _ (fun i => hw (coord i)) j

theorem pack_add (w s : Axis →₀ ℕ) : pack (w+s) = pack w + pack s :=
  encode_add _ _ _

theorem pack_sub {w s : Axis →₀ ℕ} (h : w ≤ s) :
    pack (s-w) = pack s - pack w := encode_sub (fun i => h (coord i))

theorem packed_fits {w s : Axis →₀ ℕ} (hw : ∀ i, w i < 8) (hs : ∀ i, s i < 8) :
    ((((pack s ||| 0x888888888) - pack w) &&& 0x888888888) == 0x888888888) = true ↔ w ≤ s := by
  have h := guard 9 (fun j => w (coord j)) (fun j => s (coord j)) (fun j => hw _) (fun j => hs _)
  change _ = 0x888888888 ↔ _ at h
  rw [beq_iff_eq]
  refine h.trans ⟨?_,fun hh j => hh _⟩
  intro hh i
  simpa [coord] using hh (finProdFinEquiv i)

theorem pack_target : pack GridBoardCoefficient.target = 0x555555555 := by rfl

theorem encode_digits (k s : ℕ) (hs : s < 16^k) :
    encode k (fun i => (s >>> (4*i.val)) % 16) = s := by
  induction k generalizing s with
  | zero => simp only [pow_zero] at hs; simp only [encode]; omega
  | succ k ih =>
    have hdiv : s/16 < 16^k := by rw [pow_succ] at hs; exact (Nat.div_lt_iff_lt_mul (by decide)).mpr hs
    have tail (j : Fin k) : (s >>> (4*j.succ.val)) % 16 =
        ((s/16) >>> (4*j.val)) % 16 := by
      rw [show 4*j.succ.val = 4+4*j.val by simp [Fin.val_succ]; omega,Nat.shiftRight_add]
      rw [Nat.shiftRight_eq_div_pow s 4]
    simp only [encode,Fin.val_zero,Nat.mul_zero,Nat.shiftRight_zero,tail,ih _ hdiv]
    exact Nat.mod_add_div _ _

noncomputable def unpack (s : ℕ) : Axis →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (s >>> (4*(finProdFinEquiv i).val)) % 16

theorem unpack_coord (s : ℕ) (j : Fin 9) :
    unpack s (coord j) = (s >>> (4*j.val)) % 16 := by simp [unpack,coord]

theorem pack_unpack {s : ℕ} (hs : s < 16^9) : pack (unpack s) = s := by
  simp only [pack,unpack_coord,encode_digits 9 s hs]

theorem unpack_pack {s : Axis →₀ ℕ} (hs : ∀ i, s i < 16) : unpack (pack s) = s := by
  ext i
  change (pack s >>> (4*(finProdFinEquiv i).val)) % 16 = s i
  simpa [coord] using pack_digit hs (finProdFinEquiv i)

#print axioms pack_unpack
#print axioms packed_fits
end GridPacked

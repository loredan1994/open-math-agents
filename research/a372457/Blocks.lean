import Ordinarybob
namespace Israel372457
open OMA.R_oeis_a372457_R2

/-- Lift a simple nontrivial cube root of unity from m to m². These
calculations only generate the certificate; root validity is checked directly. -/
def liftPair (seed : ℕ × ℕ) : ℕ × ℕ :=
  let (m,r) := seed
  let digit := ((r*r+r+1)/m * (2*r+1) * ((2*m+1)/3)) % m
  (m*m, r+m*digit)

def lifted (p r : ℕ) : ℕ → ℕ × ℕ
  | 0 => (p,r)
  | j+1 => liftPair (lifted p r j)

/-- A single least root at the left endpoint bounds every exponent in a block. -/
def covers (p root : ℕ) (top : ℕ) : ℕ → List ℕ → Bool
  | lo, [] => decide (top < lo)
  | lo, hi :: rest =>
    let m := p^lo
    let r := root % m
    decide (7^hi ≤ min r (m-1-r)) && covers p root top (hi+1) rest

theorem covers_sound {p root e top lo : ℕ} (hp : p.Prime)
    (he : 0 < e) (hroot : p^e ∣ root^2+root+1) (hs : ¬ p ∣ 2*root+1)
    (endpt : top ≤ e) (start : 0 < lo) (blocks : List ℕ)
    (hc : covers p root top lo blocks = true) {n k : ℕ}
    (hn : lo ≤ n) (ht : n ≤ top) (small : k < 7^n) :
    ¬ p^n ∣ k^2+k+1 := by
  induction blocks generalizing lo with
  | nil => simp [covers] at hc; omega
  | cons hi rest ih =>
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases h : n ≤ hi
    · intro hd
      have least := reduced_root_least hp start (hn.trans (ht.trans endpt)) hroot hs
      have bound := least.2 (show k ∈ _ from (Nat.pow_dvd_pow p hn).trans hd)
      have upper := small.trans_le (Nat.pow_le_pow_right (by decide : 0 < 7) h)
      exact (Nat.not_lt_of_ge (hc.1.trans bound)) upper
    · exact ih (by omega) hc.2 (by omega)
end Israel372457

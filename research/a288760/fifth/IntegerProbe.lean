import TargetInteger
namespace Reachable.Natural.Cert

/-- Exact comparison by cross multiplication in the certified sorted dictionary. -/
def containsFrac (a b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, lo, hi =>
    if lo ≥ hi then false else
      let mid := (lo+hi)/2
      let v := readFrac mid
      match compare (a*v.2) (v.1*b) with
      | .eq => true
      | .lt => containsFrac a b f lo mid
      | .gt => containsFrac a b f (mid+1) hi

def detects (k i : ℕ) : Bool :=
  let x := readFrac i
  let a := x.1
  let b := x.2
  let hit := fun c d => containsFrac c d 16 0 37761
  (a ≤ k*b && hit (k*b-a) b) || hit (k*b+a) b ||
    (a != 0 && (hit (k*b) a || hit (k*a) b))

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
theorem pilot9719 : ((List.range 256).any (detects 9719)) = false := by decide +kernel
end Reachable.Natural.Cert
#print axioms Reachable.Natural.Cert.pilot9719

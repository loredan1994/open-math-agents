"""Emit a finite Lean certificate using a sparse cover of the exponent range."""
from pathlib import Path

primes = [(13, 3), (19, 7), (31, 5), (37, 10), (43, 6)]
top = 10_000
code = ['import Blocks', 'namespace Israel372457', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 4096']
for p, seed in primes:
    r, m = seed, p
    for _ in range(14):
        t = ((r*r+r+1)//m * (2*r+1) * ((2*m+1)//3)) % m
        r, m = r + m*t, m*m
    assert (r*r+r+1) % m == 0
    lo, blocks = 129, []
    while lo <= top:
        modulus = p**lo
        residue = r % modulus
        lower = min(residue, modulus-1-residue)
        left, right = lo, top
        assert 7**left <= lower
        while left < right:
            mid = (left+right+1)//2
            if 7**mid <= lower:
                left = mid
            else:
                right = mid-1
        blocks.append(left)
        lo = left+1
    print(p, len(blocks))
    code.append(f"""
theorem excludes_{p} {{n k : ℕ}} (hn : 129 ≤ n) (ht : n ≤ 10000) (small : k < 7^n) :
    ¬ {p}^n ∣ k^2+k+1 := by
  let root := (lifted {p} {seed} 14).2
  let blocks : List ℕ := {blocks}
  apply covers_sound (e := 16384) (lo := 129) (top := 10000) (root := root)
    (by decide) (by decide) ?_ ?_ (by decide) (by decide) blocks ?_ hn ht small
  · dsimp only [root]; decide +kernel
  · dsimp only [root]; decide +kernel
  · dsimp only [root, blocks]; decide +kernel""")
code.append('end Israel372457')
Path(__file__).with_name('TenThousand.lean').write_text('\n'.join(code)+'\n')

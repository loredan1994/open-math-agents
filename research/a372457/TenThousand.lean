import Blocks
namespace Israel372457
set_option maxHeartbeats 0
set_option maxRecDepth 4096

theorem excludes_13 {n k : ℕ} (hn : 129 ≤ n) (ht : n ≤ 10000) (small : k < 7^n) :
    ¬ 13^n ∣ k^2+k+1 := by
  let root := (lifted 13 3 14).2
  let blocks : List ℕ := [169, 223, 294, 387, 510, 672, 886, 1168, 1540, 2030, 2676, 3527, 4648, 6126, 8074, 10000]
  apply covers_sound (e := 16384) (lo := 129) (top := 10000) (root := root)
    (by decide) (by decide) ?_ ?_ (by decide) (by decide) blocks ?_ hn ht small
  · dsimp only [root]; decide +kernel
  · dsimp only [root]; decide +kernel
  · dsimp only [root, blocks]; decide +kernel

theorem excludes_19 {n k : ℕ} (hn : 129 ≤ n) (ht : n ≤ 10000) (small : k < 7^n) :
    ¬ 19^n ∣ k^2+k+1 := by
  let root := (lifted 19 7 14).2
  let blocks : List ℕ := [194, 293, 444, 672, 1016, 1537, 2326, 3520, 5327, 8061, 10000]
  apply covers_sound (e := 16384) (lo := 129) (top := 10000) (root := root)
    (by decide) (by decide) ?_ ?_ (by decide) (by decide) blocks ?_ hn ht small
  · dsimp only [root]; decide +kernel
  · dsimp only [root]; decide +kernel
  · dsimp only [root, blocks]; decide +kernel

theorem excludes_31 {n k : ℕ} (hn : 129 ≤ n) (ht : n ≤ 10000) (small : k < 7^n) :
    ¬ 31^n ∣ k^2+k+1 := by
  let root := (lifted 31 5 14).2
  let blocks : List ℕ := [227, 401, 708, 1250, 2207, 3896, 6876, 10000]
  apply covers_sound (e := 16384) (lo := 129) (top := 10000) (root := root)
    (by decide) (by decide) ?_ ?_ (by decide) (by decide) blocks ?_ hn ht small
  · dsimp only [root]; decide +kernel
  · dsimp only [root]; decide +kernel
  · dsimp only [root, blocks]; decide +kernel

theorem excludes_37 {n k : ℕ} (hn : 129 ≤ n) (ht : n ≤ 10000) (small : k < 7^n) :
    ¬ 37^n ∣ k^2+k+1 := by
  let root := (lifted 37 10 14).2
  let blocks : List ℕ := [238, 442, 821, 1523, 2826, 5245, 9733, 10000]
  apply covers_sound (e := 16384) (lo := 129) (top := 10000) (root := root)
    (by decide) (by decide) ?_ ?_ (by decide) (by decide) blocks ?_ hn ht small
  · dsimp only [root]; decide +kernel
  · dsimp only [root]; decide +kernel
  · dsimp only [root, blocks]; decide +kernel

theorem excludes_43 {n k : ℕ} (hn : 129 ≤ n) (ht : n ≤ 10000) (small : k < 7^n) :
    ¬ 43^n ∣ k^2+k+1 := by
  let root := (lifted 43 6 14).2
  let blocks : List ℕ := [247, 478, 925, 1788, 3457, 6683, 10000]
  apply covers_sound (e := 16384) (lo := 129) (top := 10000) (root := root)
    (by decide) (by decide) ?_ ?_ (by decide) (by decide) blocks ?_ hn ht small
  · dsimp only [root]; decide +kernel
  · dsimp only [root]; decide +kernel
  · dsimp only [root, blocks]; decide +kernel
end Israel372457

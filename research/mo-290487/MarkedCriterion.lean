import Catalogue
import Fibers
namespace Vincular
open OMA.S_mo_290487
abbrev Stats := ℕ × ℕ × ℕ × ℕ
def omitAnchor (z : Stats) := (z.2.2.1,z.2.1,z.2.2.2)
def successFirst (z : Stats) := (z.2.2.1,z.1,z.2.1,z.2.2.2)

theorem exact_marked_fibers (X Y : Multiset Stats) (n : ℕ)
    (xb : ∀ z∈X, z.2.2.1 ≤ n) (yb : ∀ z∈Y, z.2.2.1 ≤ n)
    (withoutAnchor : ∀ a r j, j ≤ n →
      (∑ t ∈ Finset.range (n+1), (X.map omitAnchor).count (t,a,r)*t.choose j) =
       ∑ t ∈ Finset.range (n+1), (Y.map omitAnchor).count (t,a,r)*t.choose j)
    (positiveAnchor : ∀ k a r j, 0 < k → j ≤ n →
      (∑ t ∈ Finset.range (n+1), X.count (k,a,t,r)*t.choose j) =
       ∑ t ∈ Finset.range (n+1), Y.count (k,a,t,r)*t.choose j) : X=Y := by
  have bound (Z : Multiset Stats) (h : ∀ z∈Z, z.2.2.1≤n) :
      ∀ v∈Z.map omitAnchor, v.1≤n := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hv
    exact h z hz
  have total : X.map omitAnchor = Y.map omitAnchor := by
    apply bounded_moment_ext n _ _ (bound X xb) (bound Y yb)
    rintro ⟨a,r⟩ j
    exact withoutAnchor a r j
  have marg := congrArg (Multiset.map (fun v : ℕ × ℕ × ℕ => (v.2.1,v.1,v.2.2))) total
  rw [Multiset.map_map,Multiset.map_map] at marg
  apply dist_from_positive _ _ marg
  rintro k ⟨a,s,r⟩ hk
  by_cases hs : s ≤ n
  · exact recover_fibers n _ _ (positiveAnchor k a r · hk) s hs
  · rw [Multiset.count_eq_zero_of_notMem,Multiset.count_eq_zero_of_notMem]
    · exact fun h => hs (yb _ h)
    · exact fun h => hs (xb _ h)

#print axioms exact_marked_fibers
end Vincular

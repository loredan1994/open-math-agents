import Tables
namespace Reachable.Natural

/-- A rectangle contains the results from every ordered input pair in it. -/
def tile (xs ys : List Frac) : List Frac :=
  xs.flatMap fun x => ys.flatMap fun y => (ops x y).map norm

def rect (xs ys : List Frac) : Std.TreeSet Frac lexOrd.compare :=
  Std.TreeSet.ofList (tile xs ys) lexOrd.compare

theorem mem_rect (xs ys : List Frac) (w : Frac) :
    w ∈ (rect xs ys).toList ↔ ∃ x ∈ xs, ∃ y ∈ ys, ∃ r ∈ ops x y, norm r = w := by
  simp [rect,tile,List.mem_flatMap]

theorem row_blocks (blocks : List (List Frac)) (ys : List Frac) :
    (next ys).toFinset = (blocks.flatMap (fun xs => (rect xs ys).toList)).toFinset
      ↔ ∀ w, (w ∈ next ys ↔ ∃ xs ∈ blocks, w ∈ (rect xs ys).toList) := by
  simp [Finset.ext_iff,List.mem_flatMap]

theorem rows_exact {blocks : List (List Frac)} {ys : List Frac}
    (h : ∀ x, x ∈ ys ↔ ∃ xs ∈ blocks, x ∈ xs) :
    (next ys).toFinset = (blocks.flatMap (fun xs => (rect xs ys).toList)).toFinset := by
  apply (row_blocks blocks ys).mpr
  intro w
  change w ∈ (rect ys ys).toList ↔ _
  simp only [mem_rect]
  constructor
  · rintro ⟨x,hx,y,hy,r,hr,eq⟩
    obtain ⟨xs,hm,hi⟩ := (h x).mp hx
    exact ⟨xs,hm,x,hi,y,hy,r,hr,eq⟩
  · rintro ⟨xs,hm,x,hi,y,hy,r,hr,eq⟩
    exact ⟨x,(h x).mpr ⟨xs,hm,hi⟩,y,hy,r,hr,eq⟩
end Reachable.Natural
#print axioms Reachable.Natural.rows_exact

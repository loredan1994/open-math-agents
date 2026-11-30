import OMAReductions.R_oeis_a146126_R1

/- Extends @Mapika's six-point window argument to labelled occurrences.
Overlapping or repeated placements may use the same physical board cell. -/
open private SquareWindows.axis_set SquareWindows.window SquareWindows.Near
  SquareWindows.Connected SquareWindows.linked_sym SquareWindows.linked SquareWindows.linked_near from OMAReductions.R_oeis_a146126_R1

namespace GridWindowMultiplicity
open Finset
variable {α : Type*} [DecidableEq α] {n : ℕ}

abbrev Cell (n : ℕ) := Fin n × Fin n

inductive Grows (loc : α → Cell n) : Finset α → Prop
  | one (x : α) : Grows loc {x}
  | add {s : Finset α} {x : α} (prev : Grows loc s) (fresh : x ∉ s)
      (nearby : ∃ y ∈ s, SquareWindows.linked (loc y) (loc x)) : Grows loc (insert x s)

theorem spread {loc : α → Cell n} {s : Finset α} (h : Grows loc s) :
    ∀ x ∈ s, ∀ y ∈ s,
      (loc x).1.val ≤ (loc y).1.val + 2 * (s.card - 1) ∧
      (loc x).2.val ≤ (loc y).2.val + 2 * (s.card - 1) := by
  induction h with
  | one => simp
  | @add s z prev fresh nearby ih =>
    obtain ⟨u, hu, hlink⟩ := nearby
    obtain ⟨ha,hb,hc,hd⟩ := SquareWindows.linked_near hlink
    have hs : 0 < s.card := card_pos.mpr ⟨u,hu⟩
    rw [card_insert_of_notMem fresh]
    intro x hx y hy
    simp only [mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · omega
    · have := ih u hu y hy
      omega
    · have := ih x hx u hu
      omega
    · have := ih x hx y hy
      omega

/-- If six labelled occurrences form a connected cluster, one of the nine windows
contains all six, even when different labels refer to the same cell. -/
theorem sharedWindowOfSix (hn : 13 ≤ n) {loc : α → Cell n} {s : Finset α}
    (hg : Grows loc s) (hs : s.card = 6) :
    ∃ r ≤ 2, ∃ t ≤ 2, ∀ x ∈ s, loc x ∈ SquareWindows.window n r t := by
  have ne : s.Nonempty := card_pos.mp (by omega)
  have bounds : ∀ p ∈ s.image loc, ∀ q ∈ s.image loc,
      p.1.val ≤ q.1.val + 10 ∧ p.2.val ≤ q.2.val + 10 := by
    intro p hp q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    simpa [hs] using spread hg x hx y hy
  obtain ⟨r,hr,hrow⟩ := SquareWindows.axis_set hn (s.image loc) (ne.image _) Prod.fst
    (fun p hp q hq => (bounds p hp q hq).1)
  obtain ⟨t,ht,hcol⟩ := SquareWindows.axis_set hn (s.image loc) (ne.image _) Prod.snd
    (fun p hp q hq => (bounds p hp q hq).2)
  refine ⟨r,hr,t,ht,?_⟩
  intro x hx
  have hp := mem_image_of_mem loc hx
  exact mem_filter.mpr ⟨mem_univ _,(hrow _ hp).1,(hrow _ hp).2,hcol _ hp⟩

/-- Under the nine window capacities every connected cluster has at most five
labelled occurrences. This is the support bound needed in the cluster expansion. -/
theorem clusterSize (hn : 13 ≤ n) (loc : α → Cell n) (u : Finset α)
    (cap : ∀ r ≤ 2, ∀ t ≤ 2, (u.filter fun x => loc x ∈ SquareWindows.window n r t).card ≤ 5)
    {s : Finset α} (hg : Grows loc s) : s ⊆ u → s.card ≤ 5 := by
  induction hg with
  | one => simp
  | @add s x prev fresh nearby ih =>
    intro sub
    have hprev := ih (fun y hy => sub (mem_insert_of_mem hy))
    by_contra! hlarge
    have hs : (insert x s).card = 6 := by rw [card_insert_of_notMem fresh] at *; omega
    obtain ⟨r,hr,t,ht,hw⟩ := sharedWindowOfSix hn (.add prev fresh nearby) hs
    have subw : insert x s ⊆ u.filter (fun y => loc y ∈ SquareWindows.window n r t) :=
      fun y hy => mem_filter.mpr ⟨sub hy,hw y hy⟩
    have := (card_le_card subw).trans (cap r hr t ht)
    omega

/-- Every nonempty set whose only nonempty closed subset is itself admits a growth order. -/
theorem growsOfClosure {loc : α → Cell n} {s : Finset α} (hs : s.Nonempty)
    (whole : ∀ t ⊆ s, t.Nonempty →
      (∀ x ∈ t, ∀ y ∈ s, SquareWindows.linked (loc x) (loc y) → y ∈ t) → t = s) :
    Grows loc s := by
  classical
  obtain ⟨x,hx⟩ := hs
  let candidates := s.powerset.filter (Grows loc)
  have first : {x} ∈ candidates :=
    mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx), Grows.one x⟩
  obtain ⟨t,ht,maximal⟩ := exists_max_image candidates card ⟨_,first⟩
  have htg := (mem_filter.mp ht).2
  have hsub := mem_powerset.mp (mem_filter.mp ht).1
  have hn : t.Nonempty := card_pos.mp (by have := maximal _ first; simpa using this)
  suffices t = s by simpa only [← this] using htg
  apply whole t hsub hn
  intro u hu v hv hl
  by_contra missing
  have hext : insert v t ∈ candidates :=
    mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hv hsub), Grows.add htg missing ⟨u,hu,hl⟩⟩
  have := maximal _ hext
  rw [card_insert_of_notMem missing] at this
  omega

/-- A closed subset that contains any occurrence in a grown cluster contains all of it. -/
theorem absorb {loc : α → Cell n} {s t u : Finset α} (hg : Grows loc s)
    (closing : ∀ x ∈ t, ∀ y ∈ u, SquareWindows.linked (loc x) (loc y) → y ∈ t)
    (sub : s ⊆ u) {z : α} (hz : z ∈ s) (zt : z ∈ t) : s ⊆ t := by
  induction hg generalizing z with
  | one x =>
    have := mem_singleton.mp hz
    subst z
    exact singleton_subset_iff.mpr zt
  | @add s v prev fresh near ih =>
    obtain ⟨x,hx,hlink⟩ := near
    have sub' : s ⊆ u := fun y hy => sub (mem_insert_of_mem hy)
    have vu : v ∈ u := sub (mem_insert_self _ _)
    have old : s ⊆ t := by
      rcases mem_insert.mp hz with rfl | hm
      · exact ih sub' hx (closing _ zt _ (sub' hx) (SquareWindows.linked_sym hlink))
      · exact ih sub' hm zt
    exact insert_subset (closing _ (old hx) _ vu hlink) old

theorem growsUnion {loc : α → Cell n} {s t : Finset α} (hs : Grows loc s)
    (ht : Grows loc t) {x y : α} (hx : x ∈ s) (hy : y ∈ t)
    (hxy : SquareWindows.linked (loc x) (loc y)) : Grows loc (s ∪ t) := by
  apply growsOfClosure ⟨x, mem_union_left _ hx⟩
  intro v hv hne closed
  apply Subset.antisymm hv
  obtain ⟨z,hz⟩ := hne
  have hsu : s ⊆ s ∪ t := subset_union_left
  have htu : t ⊆ s ∪ t := subset_union_right
  rcases mem_union.mp (hv hz) with hzs | hzt
  · have sv := absorb hs closed hsu hzs hz
    have tv := absorb ht closed htu hy (closed _ (sv hx) _ (htu hy) hxy)
    exact union_subset sv tv
  · have tv := absorb ht closed htu hzt hz
    have sv := absorb hs closed hsu hx (closed _ (tv hy) _ (hsu hx) (SquareWindows.linked_sym hxy))
    exact union_subset sv tv

#print axioms growsUnion
#print axioms clusterSize
def label (i : ℕ) : Cell n ↪ ℕ × Cell n := ⟨fun p => (i,p), fun _ _ h => congrArg Prod.snd h⟩

theorem mem_label (i : ℕ) (s : Finset (Cell n)) (x : ℕ × Cell n) :
    x ∈ s.map (label i) ↔ x.1 = i ∧ x.2 ∈ s := by
  rcases x with ⟨j,p⟩
  constructor
  · intro h
    obtain ⟨u,hu,he⟩ := mem_map.mp h
    change (i,u) = (j,p) at he
    cases he
    exact ⟨rfl,hu⟩
  · rintro ⟨hj,hp⟩
    change j = i at hj
    subst j
    exact mem_map_of_mem (label i) hp

theorem labelledGrows (i : ℕ) {s : Finset (Cell n)} (h : SquareWindows.Connected s) :
    Grows Prod.snd (s.map (label i)) := by
  induction h with
  | one p => simpa using (Grows.one (loc := Prod.snd) (label i p))
  | @add s q h hq near ih =>
    obtain ⟨p,hp,link⟩ := near
    rw [map_insert]
    exact Grows.add ih (by simpa using hq) ⟨_,mem_map_of_mem _ hp,link⟩

theorem labelDisjoint (i j : ℕ) (h : i ≠ j) (s t : Finset (Cell n)) :
    Disjoint (s.map (label i)) (t.map (label j)) := by
  apply disjoint_left.mpr
  intro x hx hy
  exact h (((mem_label _ _ _).mp hx).1.symm.trans ((mem_label _ _ _).mp hy).1)

def taggedTriple (a b c : Finset (Cell n)) : Finset (ℕ × Cell n) :=
  a.map (label 0) ∪ b.map (label 1) ∪ c.map (label 2)

theorem tripleCard (a b c : Finset (Cell n)) :
    (taggedTriple a b c).card = a.card + b.card + c.card := by
  unfold taggedTriple
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨labelDisjoint _ _ (by decide) _ _,
    labelDisjoint _ _ (by decide) _ _⟩), card_union_of_disjoint (labelDisjoint _ _ (by decide) _ _)]
  simp

theorem filterTriple (a b c w : Finset (Cell n)) :
    (taggedTriple a b c).filter (fun x => x.2 ∈ w) = taggedTriple (a ∩ w) (b ∩ w) (c ∩ w) := by
  ext x
  simp only [taggedTriple, mem_filter, mem_union, mem_label, mem_inter]
  tauto

theorem linkedTripleTooLarge (hn : 13 ≤ n) {a b c : Finset (Cell n)}
    (ha : SquareWindows.Connected a) (hb : SquareWindows.Connected b) (hc : SquareWindows.Connected c)
    (hsize : 5 < a.card + b.card + c.card)
    (hab : ∃ p ∈ a, ∃ q ∈ b, SquareWindows.linked p q)
    (hbc : ∃ q ∈ b, ∃ v ∈ c, SquareWindows.linked q v) :
    ∃ r ≤ 2, ∃ t ≤ 2,
      5 < (a ∩ SquareWindows.window n r t).card + (b ∩ SquareWindows.window n r t).card +
        (c ∩ SquareWindows.window n r t).card := by
  classical
  obtain ⟨p,hp,q,hq,pq⟩ := hab
  obtain ⟨u,hu,v,hv,uv⟩ := hbc
  have ab := growsUnion (labelledGrows 0 ha) (labelledGrows 1 hb)
    (mem_map_of_mem _ hp) (mem_map_of_mem _ hq) (by exact pq)
  have allg : Grows Prod.snd (taggedTriple a b c) :=
    growsUnion ab (labelledGrows 2 hc) (mem_union_right _ (mem_map_of_mem _ hu))
      (mem_map_of_mem _ hv) (by exact uv)
  by_contra! cap
  have h := clusterSize hn Prod.snd (taggedTriple a b c)
    (fun r hr t ht => by rw [filterTriple, tripleCard]; exact cap r hr t ht) allg Subset.rfl
  rw [tripleCard] at h
  omega

#print axioms linkedTripleTooLarge

end GridWindowMultiplicity

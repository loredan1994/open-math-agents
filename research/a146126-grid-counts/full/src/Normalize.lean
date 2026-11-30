import Grow

/-!
Translation-normalized radius-two animals. Coordinates are integers so adjoining a
point to the left or below a shape is always defined. A canonical shape is shifted
back until both coordinate minima are zero. This is the normalization used by the
independent cluster enumerator.
-/
open Finset
namespace HardinLattice
abbrev P := ℤ × ℤ
abbrev Animal := Finset P

def shift (d : P) (s : Animal) : Animal := s.image (fun p => p+d)

theorem shift_shift (d e : P) (s : Animal) : shift d (shift e s) = shift (e+d) s := by
  simp only [shift,Finset.image_image,Function.comp_def,add_assoc]

@[simp] theorem shift_insert (d p : P) (s : Animal) : shift d (insert p s) = insert (p+d) (shift d s) := by
  simp [shift]

def corner (s : Animal) : P := if h : s.Nonempty then
  ((s.image Prod.fst).min' (h.image _),(s.image Prod.snd).min' (h.image _)) else 0

theorem corner_min {s : Animal} {p : P} (hp : p ∈ s) :
    (corner s).1 ≤ p.1 ∧ (corner s).2 ≤ p.2 := by
  have ne : s.Nonempty := ⟨p,hp⟩
  simp only [corner,dif_pos ne]
  exact ⟨min'_le _ _ (mem_image_of_mem _ hp),min'_le _ _ (mem_image_of_mem _ hp)⟩

theorem reaches_corner {s : Animal} (ne : s.Nonempty) :
    (∃ p ∈ s, p.1=(corner s).1) ∧ ∃ p ∈ s, p.2=(corner s).2 := by
  simp only [corner,dif_pos ne]
  exact ⟨mem_image.mp (min'_mem _ _),mem_image.mp (min'_mem _ _)⟩

theorem corner_shift (d : P) {s : Animal} (ne : s.Nonempty) : corner (shift d s) = corner s + d := by
  obtain ⟨⟨x,hx,ex⟩,y,hy,ey⟩ := reaches_corner ne
  have ne' : (shift d s).Nonempty := ne.image _
  obtain ⟨⟨z,hz,ez⟩,w,hw,ew⟩ := reaches_corner ne'
  obtain ⟨z',hz',rfl⟩ := mem_image.mp hz
  obtain ⟨w',hw',rfl⟩ := mem_image.mp hw
  have lower₁ := (corner_min hx).1
  have lower₂ := (corner_min hy).2
  have l₁ := (corner_min hz').1
  have l₂ := (corner_min hw').2
  have u₁ := (corner_min (s := shift d s) (p := x+d) (mem_image_of_mem _ hx)).1
  have u₂ := (corner_min (s := shift d s) (p := y+d) (mem_image_of_mem _ hy)).2
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] at * <;> omega

def normalize (s : Animal) : Animal := shift (-corner s) s

theorem normalize_shift (d : P) (s : Animal) : normalize (shift d s) = normalize s := by
  by_cases ne : s.Nonempty
  · rw [normalize,corner_shift d ne,shift_shift]
    have eq : d + -(corner s + d) = -corner s := by abel
    rw [eq]
    rfl
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp ne
    simp [normalize,shift]

theorem normalize_insert (s : Animal) (q : P) :
    normalize (insert (q-corner s) (normalize s)) = normalize (insert q s) := by
  simpa only [sub_eq_add_neg,shift_insert,normalize] using normalize_shift (-corner s) (insert q s)

def units : Animal := {(1,0),(-1,0),(0,1),(0,-1)}
def jumps : Animal := insert 0 (units ∪ units.biUnion fun v => units.image (fun u => v+u))
def touching (s : Animal) : Animal := s.biUnion fun p => jumps.image fun d => p+d

def next (s : Animal) : Finset Animal :=
  ((touching s) \ s).image fun q => normalize (insert q s)

def shapes : ℕ → Finset Animal
  | 0 => {{0}}
  | k+1 => (shapes k).biUnion next

def pos {n} (p : HardinGrow.Cell n) : P := (p.1.val,p.2.val)
theorem pos_injective (n : ℕ) : Function.Injective (@pos n) := by
  intro p q h
  obtain ⟨a,b⟩ := p
  obtain ⟨i,j⟩ := q
  simpa [pos,Prod.mk.injEq,Fin.ext_iff] using h

theorem delta_adj {n} {p q : HardinGrow.Cell n} (ha : OMA.S_oeis_a146126.Adj p q) :
    pos q - pos p ∈ units := by
  obtain ⟨a,b⟩ := p
  obtain ⟨i,j⟩ := q
  change (a=i ∧ (b.val+1=j.val ∨ j.val+1=b.val)) ∨ (b=j ∧ (a.val+1=i.val ∨ i.val+1=a.val)) at ha
  rcases ha with ⟨rfl,h|h⟩ | ⟨rfl,h|h⟩ <;>
    simp [units,pos,Prod.ext_iff] <;> omega

open private SquareWindows.linked SquareWindows.Connected SquareWindows.Connected.one SquareWindows.Connected.add
  SquareWindows.connected_nonempty from OMAReductions.R_oeis_a146126_R1

theorem delta_linked {n} {p q : HardinGrow.Cell n} (h : SquareWindows.linked p q) :
    pos q - pos p ∈ jumps := by
  rcases h with rfl | h | ⟨z,hz,hq⟩
  · simp [jumps]
  · exact mem_insert_of_mem (mem_union_left _ (delta_adj h))
  · apply mem_insert_of_mem
    apply mem_union_right
    exact mem_biUnion.mpr ⟨pos z-pos p,delta_adj hz,mem_image.mpr ⟨pos q-pos z,delta_adj hq,by abel⟩⟩

theorem covers {n} {s : HardinGrow.Placement n} (con : SquareWindows.Connected s) :
    normalize (s.image pos) ∈ shapes (s.card-1) := by
  induction con with
  | one p =>
    simp [shapes,corner,shift,normalize]
  | @add s q con fresh linked ih =>
    have ne := SquareWindows.connected_nonempty con
    have posc := Finset.card_pos.mpr ne
    rw [card_insert_of_notMem fresh,Finset.image_insert]
    have ck : s.card+1-1 = (s.card-1)+1 := by omega
    rw [ck]
    apply mem_biUnion.mpr
    refine ⟨_,ih,?_⟩
    let a := corner (s.image pos)
    have nf : pos q-a ∉ normalize (s.image pos) := by
      intro hm
      obtain ⟨v,hv,he⟩ := mem_image.mp hm
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
      change pos p + -a = pos q-a at he
      have eq := add_right_cancel (show pos p + -a = pos q + -a from he)
      exact fresh (pos_injective n eq ▸ hp)
    obtain ⟨p,hp,link⟩ := linked
    have hpin : pos p-a ∈ normalize (s.image pos) := mem_image_of_mem _ (mem_image_of_mem _ hp)
    have htouch : pos q-a ∈ touching (normalize (s.image pos)) := mem_biUnion.mpr
      ⟨pos p-a,hpin,mem_image.mpr ⟨pos q-pos p,delta_linked link,by abel⟩⟩
    exact mem_image.mpr ⟨pos q-a,mem_sdiff.mpr ⟨htouch,nf⟩,normalize_insert _ _⟩
end HardinLattice
#print axioms HardinLattice.covers

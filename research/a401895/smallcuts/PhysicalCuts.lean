import AllCuts
import Flags

namespace ReversalSixes
open SmallCuts

private theorem room_of_gap_digit {s : List ℕ} {t d : ℕ} (ht : t≤ s.length)
    (mem : d∈s) (left : d∉s.take t) (right : d∉s.reverse.take t) : 2*t<s.length := by
  by_contra! h
  have hd : d ∈ s.drop t := by
    have full : d ∈ s.take t ++ s.drop t := by simpa using mem
    exact (List.mem_append.mp full).resolve_left left
  have rev : d ∈ s.reverse.take (s.length-t) := by
    rw [List.take_reverse,Nat.sub_sub_self ht]
    exact List.mem_reverse.mpr hd
  exact right ((List.take_prefix_take_left (show s.length-t ≤ t by omega)).sublist.subset rev)

private theorem alphabet (A : Finset ℕ) (ds : List ℕ) (d : ℕ) (a : d∉ds) (b : d∉zeroBlock) (r : ℕ) : d∉flagWord A ds r := by
  induction r with
  | zero => simp [flagWord]
  | succ r ih => simpa only [flagWord,List.mem_append,not_or] using And.intro ih (show d∉(if r∈A then ds else zeroBlock) by split <;> assumption)

/-- The presence of either digit required by the first-departure classification
    guarantees enough room for looking ahead, even in very long pure prefixes. -/
theorem room_at_departure {s : List ℕ} {A B : Finset ℕ} {r : ℕ}
    (ht : 6*r≤ s.length) (has : 1∈s ∨ 2∈s)
    (x : s.take (6*r)=flagWord A xBlock r) (y : s.reverse.take (6*r)=flagWord B yBlock r) :
    12*r<s.length := by
  have step (d : ℕ) (mem : d∈s) (ax : d∉xBlock) (ay : d∉yBlock) (az : d∉zeroBlock) : 12*r<s.length := by
    have left := alphabet A xBlock d ax az r
    have right := alphabet B yBlock d ay az r
    rw [←x] at left; rw [←y] at right
    have m := room_of_gap_digit ht mem left right
    omega
  rcases has with one | two
  · exact step 1 one (by decide) (by decide) (by decide)
  · exact step 2 two (by decide) (by decide) (by decide)

/-- For the first registered seed, an exact complementary tiling of the earlier
    six-digit blocks can never contain the first departure at its next block.
    Every one of the fourteen first-departure patterns contains a 1 or a 2. -/
theorem complete_cut_forces_pure {s : List ℕ} {A B : Finset ℕ} {r : ℕ}
    (seed : SeedFlags A B) (unique : UniqueBelow A B r) (card : A.card*B.card=r)
    (aBound : ∀ i∈A,i<r) (bBound : ∀ i∈B,i<r)
    (hr : 3 ≤ r) (length : 302 ≤ s.length) (room : 6*r+6 ≤ s.length)
    (small : ∀ x∈s,x<10) (has : 1∈s ∨ 2∈s)
    (x : s.take (6*r)=flagWord A xBlock r) (y : s.reverse.take (6*r)=flagWord B yBlock r)
    (prod : 3*high s*low s+2=2*10^(2*s.length)) :
    IsPurePair (digitsAt s s.reverse (6*r+6)) := by
  have sizes := room_at_departure (by omega : 6*r ≤ s.length) has x y
  have readouts (k : ℕ) (kr : k+3≤r) :
      digitsAt s s.reverse (6*(k+3))=headEnds (seededHead A B k) := by
    have xpre := congrArg (List.take (6*(k+3))) x
    have ypre := congrArg (List.take (6*(k+3))) y
    have lim : 6*(k+3)≤6*r := by omega
    simp only [List.take_take,Nat.min_eq_left lim,take_flagWord A (by decide : xBlock.length=6) kr] at xpre
    simp only [List.take_take,Nat.min_eq_left lim,take_flagWord B (by decide : yBlock.length=6) kr] at ypre
    obtain ⟨hx,hy,lx,ly⟩ := seededHead_readouts seed k
    simp only [digitsAt,headEnds,xpre,ypre,hx,hy,lx,ly]
  let h := seededHead A B (r-3)
  have er : r-3+3=r := by omega
  have ea := seededHead_readouts seed (r-3)
  change h.x = _ ∧ h.y = _ ∧ h.revX = _ ∧ h.revY = _ at ea
  rw [er] at ea
  obtain ⟨ax,la⟩ := flagWord_readout_sums (by decide : xBlock.length=6) aBound
  obtain ⟨by₀,lb⟩ := flagWord_readout_sums (by decide : yBlock.length=6) bBound
  obtain ⟨lo,hi⟩ := exact_block_products (by omega : 0<r) unique card
  have pw : (1000000:ℕ)^r=10^(6*r) := by rw [pow_mul]; rfl
  rw [pw] at lo hi
  apply any_complete_cut hr length room (fun _ => by omega) small prod (seededHead_pure seed unique (r-3) (by omega))
  · simpa only [er] using readouts (r-3) (by omega)
  · change 3*h.revX*h.revY+2=_
    rw [ea.2.2.1,ea.2.2.2,la,lb]; exact lo
  · change 3*h.x*h.y+_= _
    rw [ea.1,ea.2.1,ax,by₀]; exact hi
  · intro large
    exact ⟨seededHead A B 26,seededHead_pure seed unique 26 (by omega),readouts 26 (by omega)⟩

#print axioms complete_cut_forces_pure
end ReversalSixes

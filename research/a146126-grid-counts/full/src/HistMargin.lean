import HistFast

/-! Across all sufficiently large boards, a shape sees just five possible margins on each axis. -/
open Finset HardinLattice GridPacked
namespace HardinSingle

def margin (n w x : ℕ) : ℕ × ℕ := (min 2 x,min 2 (n-1-x-w))

theorem axis_margin {n m w x y : ℕ} (hx : x+w < n) (hy : y+w < m)
    (same : margin n w x=margin m w y) {z : ℤ} (lo : -2 ≤ z) (hi : z ≤ (w : ℤ)+2) :
    (0 ≤ z+x ∧ z+x < n) ↔ (0 ≤ z+y ∧ z+y < m) := by
  unfold margin at same
  simp only [Prod.mk.injEq] at same
  omega

def bounded (s : Animal) (wx wy : ℕ) : Prop :=
  ∀ p ∈ s, 0 ≤ p.1 ∧ p.1 ≤ wx ∧ 0 ≤ p.2 ∧ p.2 ≤ wy

theorem axis_vis {n m w x y : ℕ} (hx : x+w < n) (hy : y+w < m) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (same : margin n w x=margin m w y) {z : ℤ} (lo : 0 ≤ z) (hi : z ≤ w) (i : Fin 3) :
    ((i.val : ℤ) ≤ z+x ∧ z+x < (i.val+(n-2) : ℕ)) ↔
     ((i.val : ℤ) ≤ z+y ∧ z+y < (i.val+(m-2) : ℕ)) := by
  have q := i.isLt
  have left := axis_margin hx hy same (z := z-i.val) (by omega) (by omega)
  have right := axis_margin hx hy same (z := z+(2-i.val)) (by omega) (by omega)
  omega

theorem unit_bounds {d : P} (hd : d ∈ units) : -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1 := by
  simp only [units,mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> decide

theorem relEntry_same {s : Animal} {wx wy n m x y u v : ℕ} (bound : bounded s wx wy)
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hx : x+wx < n) (hy : y+wy < n) (hu : u+wx < m) (hv : v+wy < m)
    (mx : margin n wx x=margin m wx u) (my : margin n wy y=margin m wy v) :
    relEntry n s (x,y)=relEntry m s (u,v) := by
  have on {z : P} (zx : -2 ≤ z.1) (zx' : z.1 ≤ (wx : ℤ)+2) (zy : -2 ≤ z.2) (zy' : z.2 ≤ (wy : ℤ)+2) :
      onBoard n (z+((x,y) : P)) ↔ onBoard m (z+((u,v) : P)) := by
    have lx := axis_margin hx hu mx zx zx'
    have ly := axis_margin hy hv my zy zy'
    unfold onBoard
    simp only [Prod.fst_add,Prod.snd_add]
    tauto
  have on1 {z : P} (hz : z ∈ s) {d : P} (hd : d ∈ units) :
      onBoard n ((z+d)+((x,y) : P)) ↔ onBoard m ((z+d)+((u,v) : P)) := by
    have h := bound z hz
    have hd' := unit_bounds hd
    apply on <;> simp only [Prod.fst_add,Prod.snd_add] <;> omega
  have on2 {z : P} (hz : z ∈ s) {d e : P} (hd : d ∈ units) (he : e ∈ units) :
      onBoard n ((z+d+e)+((x,y) : P)) ↔ onBoard m ((z+d+e)+((u,v) : P)) := by
    have h := bound z hz
    have hd' := unit_bounds hd
    have he' := unit_bounds he
    apply on <;> simp only [Prod.fst_add,Prod.snd_add] <;> omega
  have c : clear n s (x,y) ↔ clear m s (u,v) := by
    unfold clear
    refine forall_congr' fun z => forall_congr' fun hz => forall_congr' fun d =>
      forall_congr' fun hd => ?_
    rw [on1 hz hd]
    refine forall_congr' fun _ => forall_congr' fun _ => exists_congr fun e => ?_
    refine and_congr_right fun he => ?_
    rw [on2 hz hd he]
  have hits (N X Y : ℕ) (hX : X+wx < N) (hY : Y+wy < N) : ∀ p ∈ s, onBoard N (p+((X,Y) : P)) := by
    intro p hp
    have h := bound p hp
    unfold onBoard
    simp only [Prod.fst_add,Prod.snd_add]
    omega
  have k : relKey n s (x,y)=relKey m s (u,v) := by
    unfold relKey
    congr 1
    funext i
    congr 1
    ext z
    rw [mem_filter,mem_filter]
    apply and_congr_right
    intro hz
    obtain ⟨lX,hX,lY,hY⟩ := bound z hz
    have vx := axis_vis hx hu hn hm mx lX hX (coord i).1
    have vy := axis_vis hy hv hn hm my lY hY (coord i).2
    unfold relVisible
    simp only [Prod.fst_add,Prod.snd_add]
    tauto
  unfold relEntry
  by_cases h : clear n s (x,y)
  · rw [if_pos ⟨hits n x y hx hy,h⟩,if_pos ⟨hits m u v hu hv,c.mp h⟩,k]
  · rw [if_neg (fun h' => h h'.2),if_neg (fun h' => h (c.mpr h'.2))]
end HardinSingle
#print axioms HardinSingle.relEntry_same

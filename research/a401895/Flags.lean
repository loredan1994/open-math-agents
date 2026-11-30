import ExactTile
import DeepComplete
import TilingWords

namespace ReversalSixes

structure SeedFlags (A B : Finset ℕ) : Prop where
  a0 : 0∈A
  a1 : 1∉A
  a2 : 2∉A
  b0 : 0∈B
  b1 : 1∈B
  b2 : 2∈B

def flagAt (S : Finset ℕ) (j : ℕ) := if j∈S then 1 else 0

def seededHead (A B : Finset ℕ) : ℕ → Deep.Head
  | 0 => Deep.startHead
  | k+1 => Deep.block (seededHead A B k) (k+3) (flagAt A (k+3)) (flagAt B (k+3))

private theorem bit_extend {S : Finset ℕ} {x j : ℕ} (cap : x<2^j)
    (prev : ∀ i, x.testBit i = decide (i∈S ∧ i<j)) :
    x+flagAt S j*2^j < 2^(j+1) ∧
    ∀ i, (x+flagAt S j*2^j).testBit i = decide (i∈S ∧ i<j+1) := by
  constructor
  · by_cases hj : j∈S <;> simp only [flagAt,hj,if_true,if_false,one_mul,zero_mul,pow_succ] <;> omega
  · intro i
    rw [Nat.add_comm, Nat.mul_comm (flagAt S j), Nat.testBit_two_pow_mul_add _ cap]
    rcases lt_trichotomy i j with lt | rfl | gt
    · simp [lt,prev,lt.trans (Nat.lt_succ_self j)]
    · by_cases h : i∈S <;> simp [flagAt,h]
    · have pos : 0 < i-j := by omega
      have high : flagAt S j < 2^(i-j) := by
        have := Nat.one_lt_two_pow pos.ne'
        by_cases h : j∈S <;> simp [flagAt,h] <;> omega
      simp [Nat.testBit_lt_two_pow high,show ¬i<j by omega,show ¬i<j+1 by omega]

theorem seededHead_bits {A B : Finset ℕ} (seed : SeedFlags A B) (k : ℕ) :
    (seededHead A B k).a < 2^(k+3) ∧
    (seededHead A B k).b < 2^(k+3) ∧
    (∀ i, (seededHead A B k).a.testBit i = decide (i∈A ∧ i<k+3)) ∧
    (∀ i, (seededHead A B k).b.testBit i = decide (i∈B ∧ i<k+3)) := by
  induction k with
  | zero =>
    refine ⟨by change 1<8; decide, by change 7<8; decide, ?_, ?_⟩ <;> intro i
    · change (1 : ℕ).testBit i = decide (i∈A ∧ i<3)
      by_cases lt : i<3
      · interval_cases i <;> simp [seed.a0,seed.a1,seed.a2] <;> decide
      · have gt : (1:ℕ) < 2^i := by have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3 ≤ i); omega
        simp [lt,Nat.testBit_lt_two_pow gt]
    · change (7 : ℕ).testBit i = decide (i∈B ∧ i<3)
      by_cases lt : i<3
      · interval_cases i <;> simp [seed.b0,seed.b1,seed.b2] <;> decide
      · have gt : (7:ℕ) < 2^i := by have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3 ≤ i); omega
        simp [lt,Nat.testBit_lt_two_pow gt]
  | succ k ih =>
    obtain ⟨ac,bc,ab,bb⟩ := ih
    have ha := bit_extend ac ab
    have hb := bit_extend bc bb
    exact ⟨ha.1,hb.1,ha.2,hb.2⟩

private theorem unique_extension {A B : Finset ℕ} {h : Deep.Head} {j r : ℕ}
    (a0 : 0∈A) (b0 : 0∈B) (jp : 0<j) (jr : j<r) (uniq : UniqueBelow A B r)
    (ab : ∀ i, h.a.testBit i = decide (i∈A ∧ i<j))
    (bb : ∀ i, h.b.testBit i = decide (i∈B ∧ i<j)) :
    Deep.prevCount h j + flagAt A j + flagAt B j = 1 := by
  let l := (List.range j).filter (fun i => h.a.testBit i && h.b.testBit (j-i))
  change l.length+flagAt A j+flagAt B j=1
  obtain ⟨⟨x,y⟩,⟨mem, add⟩, unique⟩ := uniq j jr
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp mem
  dsimp at add
  have only {a b : ℕ} (ha : a∈A) (hb : b∈B) (sum : a+b=j) : a=x ∧ b=y := by
    exact Prod.mk.inj (unique (a,b) ⟨Finset.mem_product.mpr ⟨ha,hb⟩,sum⟩)
  have ha : j∈A ↔ y=0 := ⟨fun hj => (only hj b0 (by omega)).2.symm,fun e => by
    rw [show j=x by omega]; exact hx⟩
  have hb : j∈B ↔ x=0 := ⟨fun hj => (only a0 hj (by omega)).1.symm,fun e => by
    rw [show j=y by omega]; exact hy⟩
  have hmem (i : ℕ) : i∈l ↔ i=x ∧ 0<x ∧ 0<y := by
    simp only [l,List.mem_filter,List.mem_range,Bool.and_eq_true,ab,bb,decide_eq_true_eq]
    constructor
    · rintro ⟨lt,⟨ai,_⟩,bi,lt'⟩
      obtain ⟨ix,iy⟩ := only ai bi (by omega : i+(j-i)=j)
      omega
    · rintro ⟨rfl,xp,yp⟩
      have sub : j-i=y := by omega
      exact ⟨by omega,⟨hx,by omega⟩,sub ▸ hy, by omega⟩
  by_cases edge : x=0 ∨ y=0
  · have empty : l=[] := List.eq_nil_iff_forall_not_mem.mpr (by intro i hi; have := (hmem i).1 hi; omega)
    rcases edge with e | e
    · have hA : j∉A := fun mem => by have := ha.mp mem; omega
      simp [empty,flagAt,hA,hb.mpr e]
    · have hB : j∉B := fun mem => by have := hb.mp mem; omega
      simp [empty,flagAt,hB,ha.mpr e]
  · have hfs : l.toFinset={x} := by ext i; simp [hmem,show 0<x by omega,show 0<y by omega]
    have nodup : l.Nodup := List.Nodup.filter _ List.nodup_range
    have one : l.length=1 := by rw [←List.toFinset_card_of_nodup nodup,hfs]; simp
    have hA : j∉A := fun mem => by have := ha.mp mem; omega
    have hB : j∉B := fun mem => by have := hb.mp mem; omega
    simp [one,flagAt,hA,hB]

theorem seededHead_pure {A B : Finset ℕ} {r : ℕ} (seed : SeedFlags A B)
    (uniq : UniqueBelow A B r) (k : ℕ) (kr : k+3 ≤ r) :
    Deep.Pure k (seededHead A B k) := by
  induction k with
  | zero => exact .start
  | succ k ih =>
    obtain ⟨_,_,ha,hb⟩ := seededHead_bits seed k
    exact .extend (ih (by omega)) (unique_extension seed.a0 seed.b0 (by omega) (by omega) uniq ha hb)

def xBlock : List ℕ := [7,7,7,0,0,0]
def yBlock : List ℕ := [8,5,8,0,0,0]
def zeroBlock : List ℕ := [0,0,0,0,0,0]

/-- The preferred orientation for a word is first-printed digit first. -/
def flagWord (S : Finset ℕ) (block : List ℕ) : ℕ → List ℕ
  | 0 => []
  | j+1 => flagWord S block j ++ (if j∈S then block else zeroBlock)

theorem flagWord_length (S : Finset ℕ) {b : List ℕ} (hb : b.length=6) (n : ℕ) :
    (flagWord S b n).length = 6*n := by
  induction n with
  | zero => rfl
  | succ j ih =>
    by_cases h : j∈S <;> simp [flagWord,h,ih,hb,zeroBlock,Nat.mul_succ]

private theorem flagWord_step (S : Finset ℕ) {b : List ℕ} (hb : b.length=6) (j : ℕ) :
    high (flagWord S b (j+1))=10^6*high (flagWord S b j)+high b*flagAt S j ∧
    low (flagWord S b (j+1))=low (flagWord S b j)+low b*flagAt S j*10^(6*j) := by
  have ha (v w : List ℕ) : high (v++w) = 10^w.length*high v+high w := by
    simp only [high,low,List.reverse_append,Nat.ofDigits_append,List.length_reverse]; ring
  have hz : high zeroBlock=0 := by decide
  have lz : low zeroBlock=0 := by decide
  by_cases h : j∈S
  · simpa only [flagWord,flagAt,h,if_true,ha,hb,mul_one, low, Nat.ofDigits_append,
      flagWord_length _ hb, Nat.mul_comm (10^(6*j))] using
      (show True ∧ True from ⟨trivial,trivial⟩)
  · simp only [flagWord,flagAt,h,if_false,ha,show zeroBlock.length=6 by decide,hz,
      mul_zero,add_zero,zero_mul]
    simp only [low,Nat.ofDigits_append,show Nat.ofDigits 10 zeroBlock=0 by decide,mul_zero,add_zero,
      and_self]

theorem seededHead_readouts {A B : Finset ℕ} (seed : SeedFlags A B) (k : ℕ) :
    (seededHead A B k).x = high (flagWord A xBlock (k+3)) ∧
    (seededHead A B k).y = high (flagWord B yBlock (k+3)) ∧
    (seededHead A B k).revX = low (flagWord A xBlock (k+3)) ∧
    (seededHead A B k).revY = low (flagWord B yBlock (k+3)) := by
  induction k with
  | zero =>
    simp only [seededHead, flagWord,seed.a0,seed.a1,seed.a2,seed.b0,seed.b1,seed.b2,
      if_true,if_false]; decide
  | succ k ih =>
    obtain ⟨ax,ay,lx,ly⟩ := ih
    obtain ⟨hs,ls⟩ := flagWord_step A (b:=xBlock) (by decide) (k+3)
    obtain ⟨ht,lt⟩ := flagWord_step B (b:=yBlock) (by decide) (k+3)
    rw [show k+1+3=k+3+1 by omega]
    simp only [seededHead,Deep.block,hs,ls,ht,lt,ax,ay,lx,ly,
      show high xBlock=777000 by decide,show low xBlock=777 by decide,
      show high yBlock=858000 by decide,show low yBlock=858 by decide,and_self]

theorem take_flagWord (S : Finset ℕ) {b : List ℕ} (hb : b.length=6)
    {t r : ℕ} (tr : t ≤ r) : (flagWord S b r).take (6*t) = flagWord S b t := by
  induction r with
  | zero =>
    obtain rfl : t=0 := by omega
    rfl
  | succ r ih =>
    by_cases eq : t=r+1
    · subst t
      rw [←flagWord_length S hb, List.take_length]
    · have le : t≤r := by omega
      rw [flagWord, List.take_append_of_le_length (by rw [flagWord_length S hb]; omega), ih le]

theorem mem_flagWord {S : Finset ℕ} {b : List ℕ} {r d : ℕ}
    (h : d ∈ flagWord S b r) : d=0 ∨ d∈b := by
  induction r with
  | zero => simp [flagWord] at h
  | succ r ih =>
    rw [flagWord,List.mem_append] at h
    rcases h with h|h
    · exact ih h
    · by_cases mem : r∈S
      · exact Or.inr (by simpa only [if_pos mem] using h)
      · exact Or.inl (by simpa [mem,zeroBlock] using h)

theorem flagWord_digits {S : Finset ℕ} {b : List ℕ} {r d : ℕ}
    (block : b=xBlock ∨ b=yBlock) (h : d ∈ flagWord S b r) :
    d=0 ∨ d=5 ∨ d=7 ∨ d=8 := by
  rcases mem_flagWord h with e | he
  · exact Or.inl e
  · rcases block with rfl|rfl <;> simp [xBlock,yBlock] at he <;> omega

private theorem flagWord_sums (S : Finset ℕ) {b : List ℕ} (hb : b.length=6) (r : ℕ) :
    high (flagWord S b r) = high b * (∑ i ∈ Finset.range r,flagAt S i*1000000^(r-1-i)) ∧
    low (flagWord S b r) = low b * (∑ i ∈ Finset.range r,flagAt S i*1000000^i) := by
  induction r with
  | zero => simp [flagWord,high,low]
  | succ r ih =>
    obtain ⟨hi,lo⟩ := flagWord_step S hb r
    have exp : (10:ℕ)^(6*r)=1000000^r := by rw [pow_mul]; rfl
    have move : (∑ i ∈ Finset.range r,flagAt S i*1000000^(r-i)) =
        1000000*∑ i ∈ Finset.range r,flagAt S i*1000000^(r-1-i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i mem
      have := Finset.mem_range.mp mem
      rw [show r-i=(r-1-i)+1 by omega,pow_succ]; ring
    rw [hi,lo,ih.1,ih.2,Finset.sum_range_succ,Finset.sum_range_succ, exp]
    simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one,move]
    constructor <;> ring

private theorem sum_flagAt {S : Finset ℕ} {r : ℕ} (f : ℕ → ℕ)
    (bound : ∀ i∈S, i<r) :
    (∑ i ∈ Finset.range r,flagAt S i*f i) = ∑ i ∈ S, f i := by
  simp only [flagAt,ite_mul,one_mul,zero_mul,←Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  exact ⟨And.right,fun hi => ⟨bound i hi,hi⟩⟩

theorem flagWord_readout_sums {S : Finset ℕ} {b : List ℕ} (hb : b.length=6)
    {r : ℕ} (bound : ∀ i∈S, i<r) :
    high (flagWord S b r) = high b * (∑ i ∈ S,1000000^(r-1-i)) ∧
    low (flagWord S b r) = low b * (∑ i ∈ S,1000000^i) := by
  simpa only [sum_flagAt (fun i => 1000000^(r-1-i)) bound, sum_flagAt (fun i => 1000000^i) bound]
    using flagWord_sums S hb r

end ReversalSixes

#print axioms ReversalSixes.seededHead_pure
#print axioms ReversalSixes.seededHead_readouts
#print axioms ReversalSixes.flagWord_readout_sums

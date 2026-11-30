import HistAudit
namespace HistAudit
structure Bag (event : ℕ → Atom) where
  bs : List (Bucket event)
  mask : ℕ
  len : ℕ
  certifiedMask : HardinMask.cover (bs.flatMap Bucket.ids)=mask
  certifiedLength : (bs.flatMap Bucket.ids).length=len

def bag {event : ℕ → Atom} {bs : List (Bucket event)} {mask len : ℕ}
    (bits : HardinMask.cover (bs.flatMap Bucket.ids)=mask) (size : (bs.flatMap Bucket.ids).length=len) : Bag event :=
  ⟨bs,mask,len,bits,size⟩

def Bag.join {event : ℕ → Atom} (a b : Bag event) : Bag event where
  bs := a.bs++b.bs
  mask := a.mask ||| b.mask
  len := a.len+b.len
  certifiedMask := by rw [List.flatMap_append,HardinMask.append,a.certifiedMask,b.certifiedMask]
  certifiedLength := by rw [List.flatMap_append,List.length_append,a.certifiedLength,b.certifiedLength]

theorem Bag.sound {event : ℕ → Atom} (b : Bag event) (N n : ℕ) (f : ℕ → ℤ)
    (bits : b.mask=2^N-1) (size : b.len=N) :
    HistFold.eval f (numericTerms n b.bs)=((List.range N).map (fun i => (event i).value n f)).sum :=
  numeric_sound _ _ _ _ (b.certifiedMask.trans bits) (b.certifiedLength.trans size)

end HistAudit
#print axioms HistAudit.Bag.sound

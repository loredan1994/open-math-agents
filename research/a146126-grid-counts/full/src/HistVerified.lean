import HistVerifiedParts
import HistBag
namespace HardinVerified
open HistAudit
def fullBag : Bag HardinSingle.event := (Bag.join (Bag.join (Bag.join (Bag.join (bag hm0 hl0) (bag hm1 hl1)) (Bag.join (bag hm2 hl2) (Bag.join (bag hm3 hl3) (bag hm4 hl4)))) (Bag.join (Bag.join (bag hm5 hl5) (Bag.join (bag hm6 hl6) (bag hm7 hl7))) (Bag.join (bag hm8 hl8) (Bag.join (bag hm9 hl9) (bag hm10 hl10))))) (Bag.join (Bag.join (Bag.join (bag hm11 hl11) (bag hm12 hl12)) (Bag.join (bag hm13 hl13) (Bag.join (bag hm14 hl14) (bag hm15 hl15)))) (Bag.join (Bag.join (bag hm16 hl16) (Bag.join (bag hm17 hl17) (bag hm18 hl18))) (Bag.join (bag hm19 hl19) (Bag.join (bag hm20 hl20) (bag hm21 hl21))))))
def buckets := fullBag.bs
theorem checked_mask : fullBag.mask=2^6850-1 := by decide +kernel
theorem checked_size : fullBag.len=6850 := by decide +kernel
theorem sound (n : ℕ) (f : ℕ → ℤ) : HistFold.eval f (numericTerms n buckets) =
    ((List.range 6850).map (fun i => (HardinSingle.event i).value n f)).sum :=
  fullBag.sound 6850 n f checked_mask checked_size
end HardinVerified
#print axioms HardinVerified.sound

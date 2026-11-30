import HistVerified
import HistCompactData
namespace HardinVerified
open HistAudit HardinSingleTable
theorem decomp0 : g0.map Bucket.data = ignored :: c0 := by decide +kernel
theorem decomp1 : g1.map Bucket.data = c1 := by decide +kernel
theorem decomp2 : g2.map Bucket.data = c2 := by decide +kernel
theorem decomp3 : g3.map Bucket.data = c3 := by decide +kernel
theorem decomp4 : g4.map Bucket.data = c4 := by decide +kernel
theorem decomp5 : g5.map Bucket.data = c5 := by decide +kernel
theorem decomp6 : g6.map Bucket.data = c6 := by decide +kernel
theorem decomp7 : g7.map Bucket.data = c7 := by decide +kernel
theorem decomp8 : g8.map Bucket.data = c8 := by decide +kernel
theorem decomp9 : g9.map Bucket.data = c9 := by decide +kernel
theorem decomp10 : g10.map Bucket.data = c10 := by decide +kernel
theorem decomp11 : g11.map Bucket.data = c11 := by decide +kernel
theorem decomp12 : g12.map Bucket.data = c12 := by decide +kernel
theorem decomp13 : g13.map Bucket.data = c13 := by decide +kernel
theorem decomp14 : g14.map Bucket.data = c14 := by decide +kernel
theorem decomp15 : g15.map Bucket.data = c15 := by decide +kernel
theorem decomp16 : g16.map Bucket.data = c16 := by decide +kernel
theorem decomp17 : g17.map Bucket.data = c17 := by decide +kernel
theorem decomp18 : g18.map Bucket.data = c18 := by decide +kernel
theorem decomp19 : g19.map Bucket.data = c19 := by decide +kernel
theorem decomp20 : g20.map Bucket.data = c20 := by decide +kernel
theorem decomp21 : g21.map Bucket.data = c21 := by decide +kernel
theorem map_merge {ev : ℕ → Atom} (a b : Bag ev) {x y : List Atom}
    (h : a.bs.map Bucket.data=x) (j : b.bs.map Bucket.data=y) :
    (a.join b).bs.map Bucket.data=x++y := by
  change (a.bs++b.bs).map Bucket.data=_
  rw [List.map_append,h,j]

theorem atoms : buckets.map Bucket.data = ignored :: data := by
  exact (map_merge (Bag.join (Bag.join (Bag.join (bag hm0 hl0) (bag hm1 hl1)) (Bag.join (bag hm2 hl2) (Bag.join (bag hm3 hl3) (bag hm4 hl4)))) (Bag.join (Bag.join (bag hm5 hl5) (Bag.join (bag hm6 hl6) (bag hm7 hl7))) (Bag.join (bag hm8 hl8) (Bag.join (bag hm9 hl9) (bag hm10 hl10))))) (Bag.join (Bag.join (Bag.join (bag hm11 hl11) (bag hm12 hl12)) (Bag.join (bag hm13 hl13) (Bag.join (bag hm14 hl14) (bag hm15 hl15)))) (Bag.join (Bag.join (bag hm16 hl16) (Bag.join (bag hm17 hl17) (bag hm18 hl18))) (Bag.join (bag hm19 hl19) (Bag.join (bag hm20 hl20) (bag hm21 hl21))))) (map_merge (Bag.join (Bag.join (bag hm0 hl0) (bag hm1 hl1)) (Bag.join (bag hm2 hl2) (Bag.join (bag hm3 hl3) (bag hm4 hl4)))) (Bag.join (Bag.join (bag hm5 hl5) (Bag.join (bag hm6 hl6) (bag hm7 hl7))) (Bag.join (bag hm8 hl8) (Bag.join (bag hm9 hl9) (bag hm10 hl10)))) (map_merge (Bag.join (bag hm0 hl0) (bag hm1 hl1)) (Bag.join (bag hm2 hl2) (Bag.join (bag hm3 hl3) (bag hm4 hl4))) (map_merge (bag hm0 hl0) (bag hm1 hl1) decomp0 decomp1) (map_merge (bag hm2 hl2) (Bag.join (bag hm3 hl3) (bag hm4 hl4)) decomp2 (map_merge (bag hm3 hl3) (bag hm4 hl4) decomp3 decomp4))) (map_merge (Bag.join (bag hm5 hl5) (Bag.join (bag hm6 hl6) (bag hm7 hl7))) (Bag.join (bag hm8 hl8) (Bag.join (bag hm9 hl9) (bag hm10 hl10))) (map_merge (bag hm5 hl5) (Bag.join (bag hm6 hl6) (bag hm7 hl7)) decomp5 (map_merge (bag hm6 hl6) (bag hm7 hl7) decomp6 decomp7)) (map_merge (bag hm8 hl8) (Bag.join (bag hm9 hl9) (bag hm10 hl10)) decomp8 (map_merge (bag hm9 hl9) (bag hm10 hl10) decomp9 decomp10)))) (map_merge (Bag.join (Bag.join (bag hm11 hl11) (bag hm12 hl12)) (Bag.join (bag hm13 hl13) (Bag.join (bag hm14 hl14) (bag hm15 hl15)))) (Bag.join (Bag.join (bag hm16 hl16) (Bag.join (bag hm17 hl17) (bag hm18 hl18))) (Bag.join (bag hm19 hl19) (Bag.join (bag hm20 hl20) (bag hm21 hl21)))) (map_merge (Bag.join (bag hm11 hl11) (bag hm12 hl12)) (Bag.join (bag hm13 hl13) (Bag.join (bag hm14 hl14) (bag hm15 hl15))) (map_merge (bag hm11 hl11) (bag hm12 hl12) decomp11 decomp12) (map_merge (bag hm13 hl13) (Bag.join (bag hm14 hl14) (bag hm15 hl15)) decomp13 (map_merge (bag hm14 hl14) (bag hm15 hl15) decomp14 decomp15))) (map_merge (Bag.join (bag hm16 hl16) (Bag.join (bag hm17 hl17) (bag hm18 hl18))) (Bag.join (bag hm19 hl19) (Bag.join (bag hm20 hl20) (bag hm21 hl21))) (map_merge (bag hm16 hl16) (Bag.join (bag hm17 hl17) (bag hm18 hl18)) decomp16 (map_merge (bag hm17 hl17) (bag hm18 hl18) decomp17 decomp18)) (map_merge (bag hm19 hl19) (Bag.join (bag hm20 hl20) (bag hm21 hl21)) decomp19 (map_merge (bag hm20 hl20) (bag hm21 hl21) decomp20 decomp21)))))
theorem table_eval (n : ℕ) (f : ℕ → ℤ) :
    HistFold.eval f (HardinSingleTable.table n) = HistFold.eval f (numericTerms n buckets) := by
  have ids : numericTerms n buckets=(buckets.map Bucket.data).map (term n) := by
    rw [List.map_map]
    rfl
  rw [ids,atoms]
  have z : term n ignored=(0,0) := rfl
  simp only [table,List.map_cons,z,HistFold.eval,List.sum_cons,zero_mul,zero_add]
end HardinVerified
#print axioms HardinVerified.table_eval

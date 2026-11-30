import JoinPairData
import paircert.Numerical
namespace HardinPairEvent
open HistAudit
theorem data0 : group0.map Bucket.data = GridJoin.pair0 := by rfl
theorem data1 : group1.map Bucket.data = GridJoin.pair1 := by rfl
theorem data2 : group2.map Bucket.data = GridJoin.pair2 := by rfl
theorem data3 : group3.map Bucket.data = GridJoin.pair3 := by rfl
theorem data4 : group4.map Bucket.data = GridJoin.pair4 := by rfl
theorem data5 : group5.map Bucket.data = GridJoin.pair5 := by rfl
theorem data6 : group6.map Bucket.data = GridJoin.pair6 := by rfl
theorem data7 : group7.map Bucket.data = GridJoin.pair7 := by rfl
theorem data8 : group8.map Bucket.data = GridJoin.pair8 := by rfl
theorem data9 : group9.map Bucket.data = GridJoin.pair9 := by rfl
theorem data10 : group10.map Bucket.data = GridJoin.pair10 := by rfl
theorem data11 : group11.map Bucket.data = GridJoin.pair11 := by rfl
theorem data12 : group12.map Bucket.data = GridJoin.pair12 := by rfl
theorem data13 : group13.map Bucket.data = GridJoin.pair13 := by rfl
theorem data14 : group14.map Bucket.data = GridJoin.pair14 := by rfl
theorem data15 : group15.map Bucket.data = GridJoin.pair15 := by rfl
theorem data16 : group16.map Bucket.data = GridJoin.pair16 := by rfl
theorem data17 : group17.map Bucket.data = GridJoin.pair17 := by rfl
theorem data18 : group18.map Bucket.data = GridJoin.pair18 := by rfl
theorem data19 : group19.map Bucket.data = GridJoin.pair19 := by rfl
theorem data20 : group20.map Bucket.data = GridJoin.pair20 := by rfl
theorem data21 : group21.map Bucket.data = GridJoin.pair21 := by rfl
theorem data22 : group22.map Bucket.data = GridJoin.pair22 := by rfl
theorem data23 : group23.map Bucket.data = GridJoin.pair23 := by rfl
theorem data24 : group24.map Bucket.data = GridJoin.pair24 := by rfl
theorem data25 : group25.map Bucket.data = GridJoin.pair25 := by rfl
theorem data26 : group26.map Bucket.data = GridJoin.pair26 := by rfl
theorem data27 : group27.map Bucket.data = GridJoin.pair27 := by rfl
theorem data28 : group28.map Bucket.data = GridJoin.pair28 := by rfl
theorem data29 : group29.map Bucket.data = GridJoin.pair29 := by rfl
theorem data30 : group30.map Bucket.data = GridJoin.pair30 := by rfl
theorem data31 : group31.map Bucket.data = GridJoin.pair31 := by rfl
theorem data32 : group32.map Bucket.data = GridJoin.pair32 := by rfl
theorem data33 : group33.map Bucket.data = GridJoin.pair33 := by rfl
theorem data34 : group34.map Bucket.data = GridJoin.pair34 := by rfl
theorem data35 : group35.map Bucket.data = GridJoin.pair35 := by rfl
theorem data36 : group36.map Bucket.data = GridJoin.pair36 := by rfl
theorem data37 : group37.map Bucket.data = GridJoin.pair37 := by rfl
theorem data38 : group38.map Bucket.data = GridJoin.pair38 := by rfl
theorem data39 : group39.map Bucket.data = GridJoin.pair39 := by rfl
theorem data40 : group40.map Bucket.data = GridJoin.pair40 := by rfl
theorem data41 : group41.map Bucket.data = GridJoin.pair41 := by rfl
theorem data42 : group42.map Bucket.data = GridJoin.pair42 := by rfl
theorem data43 : group43.map Bucket.data = GridJoin.pair43 := by rfl
theorem data44 : group44.map Bucket.data = GridJoin.pair44 := by rfl
theorem mergeData (a b : Bag event) {s t : List Atom} (ha : a.bs.map Bucket.data=s) (hb : b.bs.map Bucket.data=t) :
    (a.join b).bs.map Bucket.data=s++t := by change (a.bs++b.bs).map Bucket.data=_; rw [List.map_append,ha,hb]
theorem merged_data : merged.map Bucket.data = GridJoin.pairAtoms :=
  (mergeData (Bag.join (Bag.join (Bag.join (Bag.join bag0 bag1) (Bag.join bag2 (Bag.join bag3 bag4))) (Bag.join (Bag.join bag5 (Bag.join bag6 bag7)) (Bag.join bag8 (Bag.join bag9 bag10)))) (Bag.join (Bag.join (Bag.join bag11 bag12) (Bag.join bag13 (Bag.join bag14 bag15))) (Bag.join (Bag.join bag16 (Bag.join bag17 bag18)) (Bag.join bag19 (Bag.join bag20 bag21))))) (Bag.join (Bag.join (Bag.join (Bag.join bag22 bag23) (Bag.join bag24 (Bag.join bag25 bag26))) (Bag.join (Bag.join bag27 (Bag.join bag28 bag29)) (Bag.join bag30 (Bag.join bag31 bag32)))) (Bag.join (Bag.join (Bag.join bag33 (Bag.join bag34 bag35)) (Bag.join bag36 (Bag.join bag37 bag38))) (Bag.join (Bag.join bag39 (Bag.join bag40 bag41)) (Bag.join bag42 (Bag.join bag43 bag44))))) (mergeData (Bag.join (Bag.join (Bag.join bag0 bag1) (Bag.join bag2 (Bag.join bag3 bag4))) (Bag.join (Bag.join bag5 (Bag.join bag6 bag7)) (Bag.join bag8 (Bag.join bag9 bag10)))) (Bag.join (Bag.join (Bag.join bag11 bag12) (Bag.join bag13 (Bag.join bag14 bag15))) (Bag.join (Bag.join bag16 (Bag.join bag17 bag18)) (Bag.join bag19 (Bag.join bag20 bag21)))) (mergeData (Bag.join (Bag.join bag0 bag1) (Bag.join bag2 (Bag.join bag3 bag4))) (Bag.join (Bag.join bag5 (Bag.join bag6 bag7)) (Bag.join bag8 (Bag.join bag9 bag10))) (mergeData (Bag.join bag0 bag1) (Bag.join bag2 (Bag.join bag3 bag4)) (mergeData bag0 bag1 data0 data1) (mergeData bag2 (Bag.join bag3 bag4) data2 (mergeData bag3 bag4 data3 data4))) (mergeData (Bag.join bag5 (Bag.join bag6 bag7)) (Bag.join bag8 (Bag.join bag9 bag10)) (mergeData bag5 (Bag.join bag6 bag7) data5 (mergeData bag6 bag7 data6 data7)) (mergeData bag8 (Bag.join bag9 bag10) data8 (mergeData bag9 bag10 data9 data10)))) (mergeData (Bag.join (Bag.join bag11 bag12) (Bag.join bag13 (Bag.join bag14 bag15))) (Bag.join (Bag.join bag16 (Bag.join bag17 bag18)) (Bag.join bag19 (Bag.join bag20 bag21))) (mergeData (Bag.join bag11 bag12) (Bag.join bag13 (Bag.join bag14 bag15)) (mergeData bag11 bag12 data11 data12) (mergeData bag13 (Bag.join bag14 bag15) data13 (mergeData bag14 bag15 data14 data15))) (mergeData (Bag.join bag16 (Bag.join bag17 bag18)) (Bag.join bag19 (Bag.join bag20 bag21)) (mergeData bag16 (Bag.join bag17 bag18) data16 (mergeData bag17 bag18 data17 data18)) (mergeData bag19 (Bag.join bag20 bag21) data19 (mergeData bag20 bag21 data20 data21))))) (mergeData (Bag.join (Bag.join (Bag.join bag22 bag23) (Bag.join bag24 (Bag.join bag25 bag26))) (Bag.join (Bag.join bag27 (Bag.join bag28 bag29)) (Bag.join bag30 (Bag.join bag31 bag32)))) (Bag.join (Bag.join (Bag.join bag33 (Bag.join bag34 bag35)) (Bag.join bag36 (Bag.join bag37 bag38))) (Bag.join (Bag.join bag39 (Bag.join bag40 bag41)) (Bag.join bag42 (Bag.join bag43 bag44)))) (mergeData (Bag.join (Bag.join bag22 bag23) (Bag.join bag24 (Bag.join bag25 bag26))) (Bag.join (Bag.join bag27 (Bag.join bag28 bag29)) (Bag.join bag30 (Bag.join bag31 bag32))) (mergeData (Bag.join bag22 bag23) (Bag.join bag24 (Bag.join bag25 bag26)) (mergeData bag22 bag23 data22 data23) (mergeData bag24 (Bag.join bag25 bag26) data24 (mergeData bag25 bag26 data25 data26))) (mergeData (Bag.join bag27 (Bag.join bag28 bag29)) (Bag.join bag30 (Bag.join bag31 bag32)) (mergeData bag27 (Bag.join bag28 bag29) data27 (mergeData bag28 bag29 data28 data29)) (mergeData bag30 (Bag.join bag31 bag32) data30 (mergeData bag31 bag32 data31 data32)))) (mergeData (Bag.join (Bag.join bag33 (Bag.join bag34 bag35)) (Bag.join bag36 (Bag.join bag37 bag38))) (Bag.join (Bag.join bag39 (Bag.join bag40 bag41)) (Bag.join bag42 (Bag.join bag43 bag44))) (mergeData (Bag.join bag33 (Bag.join bag34 bag35)) (Bag.join bag36 (Bag.join bag37 bag38)) (mergeData bag33 (Bag.join bag34 bag35) data33 (mergeData bag34 bag35 data34 data35)) (mergeData bag36 (Bag.join bag37 bag38) data36 (mergeData bag37 bag38 data37 data38))) (mergeData (Bag.join bag39 (Bag.join bag40 bag41)) (Bag.join bag42 (Bag.join bag43 bag44)) (mergeData bag39 (Bag.join bag40 bag41) data39 (mergeData bag40 bag41 data40 data41)) (mergeData bag42 (Bag.join bag43 bag44) data42 (mergeData bag43 bag44 data43 data44))))))
end HardinPairEvent
#print axioms HardinPairEvent.merged_data

import paircert.Templates
import paircert.Cert00
import paircert.Cert01
import paircert.Cert02
import paircert.Cert06
import paircert.Cert07
import paircert.Cert09
import paircert.Cert11
namespace HardinPairMargin
open HardinLattice HardinPairCodes
def offset0_5_0 : OffsetRow small0 small5 := ⟨(-3,-1),pairRow221,by right; decide +kernel⟩
def offset0_5_1 : OffsetRow small0 small5 := ⟨(-3,0),pairRow219,by right; decide +kernel⟩
def offset0_5_2 : OffsetRow small0 small5 := ⟨(-3,1),pairRow318,by right; decide +kernel⟩
def offset0_5_3 : OffsetRow small0 small5 := ⟨(-2,-2),pairRow217,by right; decide +kernel⟩
def offset0_5_4 : OffsetRow small0 small5 := ⟨(-2,-1),pairRow215,by right; decide +kernel⟩
def offset0_5_5 : OffsetRow small0 small5 := ⟨(-2,0),pairRow213,by right; decide +kernel⟩
def offset0_5_6 : OffsetRow small0 small5 := ⟨(-2,1),pairRow316,by right; decide +kernel⟩
def offset0_5_7 : OffsetRow small0 small5 := ⟨(-2,2),pairRow358,by right; decide +kernel⟩
def offset0_5_8 : OffsetRow small0 small5 := ⟨(-1,-3),pairRow211,by right; decide +kernel⟩
def offset0_5_9 : OffsetRow small0 small5 := ⟨(-1,-2),pairRow209,by right; decide +kernel⟩
def offset0_5_10 : OffsetRow small0 small5 := ⟨(-1,-1),pairRow207,by right; decide +kernel⟩
def offset0_5_11 : OffsetRow small0 small5 := ⟨(-1,0),pairRow205,by right; decide +kernel⟩
def offset0_5_12 : OffsetRow small0 small5 := ⟨(-1,1),pairRow314,by right; decide +kernel⟩
def offset0_5_13 : OffsetRow small0 small5 := ⟨(-1,2),pairRow356,by right; decide +kernel⟩
def offset0_5_14 : OffsetRow small0 small5 := ⟨(-1,3),pairRow375,by right; decide +kernel⟩
def offset0_5_15 : OffsetRow small0 small5 := ⟨(0,-2),pairRow202,by right; decide +kernel⟩
def offset0_5_16 : OffsetRow small0 small5 := ⟨(0,-1),pairRow200,by right; decide +kernel⟩
def offset0_5_17 : OffsetRow small0 small5 := ⟨(0,0),pairRow5,by left; decide +kernel⟩
def offset0_5_18 : OffsetRow small0 small5 := ⟨(0,1),pairRow13,by left; decide +kernel⟩
def offset0_5_19 : OffsetRow small0 small5 := ⟨(0,2),pairRow21,by left; decide +kernel⟩
def offset0_5_20 : OffsetRow small0 small5 := ⟨(0,3),pairRow29,by left; decide +kernel⟩
def offset0_5_21 : OffsetRow small0 small5 := ⟨(1,-1),pairRow251,by left; decide +kernel⟩
def offset0_5_22 : OffsetRow small0 small5 := ⟨(1,0),pairRow36,by left; decide +kernel⟩
def offset0_5_23 : OffsetRow small0 small5 := ⟨(1,1),pairRow44,by left; decide +kernel⟩
def offset0_5_24 : OffsetRow small0 small5 := ⟨(1,2),pairRow52,by left; decide +kernel⟩
def offset0_5_25 : OffsetRow small0 small5 := ⟨(2,0),pairRow59,by left; decide +kernel⟩
def offset0_5_26 : OffsetRow small0 small5 := ⟨(2,1),pairRow67,by left; decide +kernel⟩
def entries0_5 := [offset0_5_0,offset0_5_1,offset0_5_2,offset0_5_3,offset0_5_4,offset0_5_5,offset0_5_6,offset0_5_7,offset0_5_8,offset0_5_9,offset0_5_10,offset0_5_11,offset0_5_12,offset0_5_13,offset0_5_14,offset0_5_15,offset0_5_16,offset0_5_17,offset0_5_18,offset0_5_19,offset0_5_20,offset0_5_21,offset0_5_22,offset0_5_23,offset0_5_24,offset0_5_25,offset0_5_26]
def class0_5 : PairClass small0 small5 := ⟨entries0_5,by decide +kernel,by decide +kernel⟩
end HardinPairMargin
#print axioms HardinPairMargin.class0_5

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
def offset5_0_0 : OffsetRow small5 small0 := ⟨(-2,-1),pairRow67,by right; decide +kernel⟩
def offset5_0_1 : OffsetRow small5 small0 := ⟨(-2,0),pairRow59,by right; decide +kernel⟩
def offset5_0_2 : OffsetRow small5 small0 := ⟨(-1,-2),pairRow52,by right; decide +kernel⟩
def offset5_0_3 : OffsetRow small5 small0 := ⟨(-1,-1),pairRow44,by right; decide +kernel⟩
def offset5_0_4 : OffsetRow small5 small0 := ⟨(-1,0),pairRow36,by right; decide +kernel⟩
def offset5_0_5 : OffsetRow small5 small0 := ⟨(-1,1),pairRow251,by right; decide +kernel⟩
def offset5_0_6 : OffsetRow small5 small0 := ⟨(0,-3),pairRow29,by right; decide +kernel⟩
def offset5_0_7 : OffsetRow small5 small0 := ⟨(0,-2),pairRow21,by right; decide +kernel⟩
def offset5_0_8 : OffsetRow small5 small0 := ⟨(0,-1),pairRow13,by right; decide +kernel⟩
def offset5_0_9 : OffsetRow small5 small0 := ⟨(0,0),pairRow5,by right; decide +kernel⟩
def offset5_0_10 : OffsetRow small5 small0 := ⟨(0,1),pairRow200,by left; decide +kernel⟩
def offset5_0_11 : OffsetRow small5 small0 := ⟨(0,2),pairRow202,by left; decide +kernel⟩
def offset5_0_12 : OffsetRow small5 small0 := ⟨(1,-3),pairRow375,by left; decide +kernel⟩
def offset5_0_13 : OffsetRow small5 small0 := ⟨(1,-2),pairRow356,by left; decide +kernel⟩
def offset5_0_14 : OffsetRow small5 small0 := ⟨(1,-1),pairRow314,by left; decide +kernel⟩
def offset5_0_15 : OffsetRow small5 small0 := ⟨(1,0),pairRow205,by left; decide +kernel⟩
def offset5_0_16 : OffsetRow small5 small0 := ⟨(1,1),pairRow207,by left; decide +kernel⟩
def offset5_0_17 : OffsetRow small5 small0 := ⟨(1,2),pairRow209,by left; decide +kernel⟩
def offset5_0_18 : OffsetRow small5 small0 := ⟨(1,3),pairRow211,by left; decide +kernel⟩
def offset5_0_19 : OffsetRow small5 small0 := ⟨(2,-2),pairRow358,by left; decide +kernel⟩
def offset5_0_20 : OffsetRow small5 small0 := ⟨(2,-1),pairRow316,by left; decide +kernel⟩
def offset5_0_21 : OffsetRow small5 small0 := ⟨(2,0),pairRow213,by left; decide +kernel⟩
def offset5_0_22 : OffsetRow small5 small0 := ⟨(2,1),pairRow215,by left; decide +kernel⟩
def offset5_0_23 : OffsetRow small5 small0 := ⟨(2,2),pairRow217,by left; decide +kernel⟩
def offset5_0_24 : OffsetRow small5 small0 := ⟨(3,-1),pairRow318,by left; decide +kernel⟩
def offset5_0_25 : OffsetRow small5 small0 := ⟨(3,0),pairRow219,by left; decide +kernel⟩
def offset5_0_26 : OffsetRow small5 small0 := ⟨(3,1),pairRow221,by left; decide +kernel⟩
def entries5_0 := [offset5_0_0,offset5_0_1,offset5_0_2,offset5_0_3,offset5_0_4,offset5_0_5,offset5_0_6,offset5_0_7,offset5_0_8,offset5_0_9,offset5_0_10,offset5_0_11,offset5_0_12,offset5_0_13,offset5_0_14,offset5_0_15,offset5_0_16,offset5_0_17,offset5_0_18,offset5_0_19,offset5_0_20,offset5_0_21,offset5_0_22,offset5_0_23,offset5_0_24,offset5_0_25,offset5_0_26]
def class5_0 : PairClass small5 small0 := ⟨entries5_0,by decide +kernel,by decide +kernel⟩
end HardinPairMargin
#print axioms HardinPairMargin.class5_0

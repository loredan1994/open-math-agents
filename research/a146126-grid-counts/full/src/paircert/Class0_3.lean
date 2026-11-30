import paircert.Templates
import paircert.Cert00
import paircert.Cert01
import paircert.Cert02
import paircert.Cert03
import paircert.Cert07
import paircert.Cert08
import paircert.Cert10
import paircert.Cert11
namespace HardinPairMargin
open HardinLattice HardinPairCodes
def offset0_3_0 : OffsetRow small0 small3 := ⟨(-3,0),pairRow109,by right; decide +kernel⟩
def offset0_3_1 : OffsetRow small0 small3 := ⟨(-3,1),pairRow266,by right; decide +kernel⟩
def offset0_3_2 : OffsetRow small0 small3 := ⟨(-2,-1),pairRow107,by right; decide +kernel⟩
def offset0_3_3 : OffsetRow small0 small3 := ⟨(-2,0),pairRow105,by right; decide +kernel⟩
def offset0_3_4 : OffsetRow small0 small3 := ⟨(-2,1),pairRow264,by right; decide +kernel⟩
def offset0_3_5 : OffsetRow small0 small3 := ⟨(-2,2),pairRow335,by right; decide +kernel⟩
def offset0_3_6 : OffsetRow small0 small3 := ⟨(-1,-2),pairRow103,by right; decide +kernel⟩
def offset0_3_7 : OffsetRow small0 small3 := ⟨(-1,-1),pairRow101,by right; decide +kernel⟩
def offset0_3_8 : OffsetRow small0 small3 := ⟨(-1,0),pairRow99,by right; decide +kernel⟩
def offset0_3_9 : OffsetRow small0 small3 := ⟨(-1,1),pairRow262,by right; decide +kernel⟩
def offset0_3_10 : OffsetRow small0 small3 := ⟨(-1,2),pairRow333,by right; decide +kernel⟩
def offset0_3_11 : OffsetRow small0 small3 := ⟨(-1,3),pairRow365,by right; decide +kernel⟩
def offset0_3_12 : OffsetRow small0 small3 := ⟨(0,-3),pairRow97,by right; decide +kernel⟩
def offset0_3_13 : OffsetRow small0 small3 := ⟨(0,-2),pairRow95,by right; decide +kernel⟩
def offset0_3_14 : OffsetRow small0 small3 := ⟨(0,-1),pairRow93,by right; decide +kernel⟩
def offset0_3_15 : OffsetRow small0 small3 := ⟨(0,0),pairRow2,by left; decide +kernel⟩
def offset0_3_16 : OffsetRow small0 small3 := ⟨(0,1),pairRow9,by left; decide +kernel⟩
def offset0_3_17 : OffsetRow small0 small3 := ⟨(0,2),pairRow17,by left; decide +kernel⟩
def offset0_3_18 : OffsetRow small0 small3 := ⟨(0,3),pairRow25,by left; decide +kernel⟩
def offset0_3_19 : OffsetRow small0 small3 := ⟨(1,-2),pairRow328,by left; decide +kernel⟩
def offset0_3_20 : OffsetRow small0 small3 := ⟨(1,-1),pairRow248,by left; decide +kernel⟩
def offset0_3_21 : OffsetRow small0 small3 := ⟨(1,0),pairRow33,by left; decide +kernel⟩
def offset0_3_22 : OffsetRow small0 small3 := ⟨(1,1),pairRow40,by left; decide +kernel⟩
def offset0_3_23 : OffsetRow small0 small3 := ⟨(1,2),pairRow48,by left; decide +kernel⟩
def offset0_3_24 : OffsetRow small0 small3 := ⟨(2,-1),pairRow256,by left; decide +kernel⟩
def offset0_3_25 : OffsetRow small0 small3 := ⟨(2,0),pairRow56,by left; decide +kernel⟩
def offset0_3_26 : OffsetRow small0 small3 := ⟨(2,1),pairRow63,by left; decide +kernel⟩
def entries0_3 := [offset0_3_0,offset0_3_1,offset0_3_2,offset0_3_3,offset0_3_4,offset0_3_5,offset0_3_6,offset0_3_7,offset0_3_8,offset0_3_9,offset0_3_10,offset0_3_11,offset0_3_12,offset0_3_13,offset0_3_14,offset0_3_15,offset0_3_16,offset0_3_17,offset0_3_18,offset0_3_19,offset0_3_20,offset0_3_21,offset0_3_22,offset0_3_23,offset0_3_24,offset0_3_25,offset0_3_26]
def class0_3 : PairClass small0 small3 := ⟨entries0_3,by decide +kernel,by decide +kernel⟩
end HardinPairMargin
#print axioms HardinPairMargin.class0_3

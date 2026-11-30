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
def offset3_0_0 : OffsetRow small3 small0 := ⟨(-2,-1),pairRow63,by right; decide +kernel⟩
def offset3_0_1 : OffsetRow small3 small0 := ⟨(-2,0),pairRow56,by right; decide +kernel⟩
def offset3_0_2 : OffsetRow small3 small0 := ⟨(-2,1),pairRow256,by right; decide +kernel⟩
def offset3_0_3 : OffsetRow small3 small0 := ⟨(-1,-2),pairRow48,by right; decide +kernel⟩
def offset3_0_4 : OffsetRow small3 small0 := ⟨(-1,-1),pairRow40,by right; decide +kernel⟩
def offset3_0_5 : OffsetRow small3 small0 := ⟨(-1,0),pairRow33,by right; decide +kernel⟩
def offset3_0_6 : OffsetRow small3 small0 := ⟨(-1,1),pairRow248,by right; decide +kernel⟩
def offset3_0_7 : OffsetRow small3 small0 := ⟨(-1,2),pairRow328,by right; decide +kernel⟩
def offset3_0_8 : OffsetRow small3 small0 := ⟨(0,-3),pairRow25,by right; decide +kernel⟩
def offset3_0_9 : OffsetRow small3 small0 := ⟨(0,-2),pairRow17,by right; decide +kernel⟩
def offset3_0_10 : OffsetRow small3 small0 := ⟨(0,-1),pairRow9,by right; decide +kernel⟩
def offset3_0_11 : OffsetRow small3 small0 := ⟨(0,0),pairRow2,by right; decide +kernel⟩
def offset3_0_12 : OffsetRow small3 small0 := ⟨(0,1),pairRow93,by left; decide +kernel⟩
def offset3_0_13 : OffsetRow small3 small0 := ⟨(0,2),pairRow95,by left; decide +kernel⟩
def offset3_0_14 : OffsetRow small3 small0 := ⟨(0,3),pairRow97,by left; decide +kernel⟩
def offset3_0_15 : OffsetRow small3 small0 := ⟨(1,-3),pairRow365,by left; decide +kernel⟩
def offset3_0_16 : OffsetRow small3 small0 := ⟨(1,-2),pairRow333,by left; decide +kernel⟩
def offset3_0_17 : OffsetRow small3 small0 := ⟨(1,-1),pairRow262,by left; decide +kernel⟩
def offset3_0_18 : OffsetRow small3 small0 := ⟨(1,0),pairRow99,by left; decide +kernel⟩
def offset3_0_19 : OffsetRow small3 small0 := ⟨(1,1),pairRow101,by left; decide +kernel⟩
def offset3_0_20 : OffsetRow small3 small0 := ⟨(1,2),pairRow103,by left; decide +kernel⟩
def offset3_0_21 : OffsetRow small3 small0 := ⟨(2,-2),pairRow335,by left; decide +kernel⟩
def offset3_0_22 : OffsetRow small3 small0 := ⟨(2,-1),pairRow264,by left; decide +kernel⟩
def offset3_0_23 : OffsetRow small3 small0 := ⟨(2,0),pairRow105,by left; decide +kernel⟩
def offset3_0_24 : OffsetRow small3 small0 := ⟨(2,1),pairRow107,by left; decide +kernel⟩
def offset3_0_25 : OffsetRow small3 small0 := ⟨(3,-1),pairRow266,by left; decide +kernel⟩
def offset3_0_26 : OffsetRow small3 small0 := ⟨(3,0),pairRow109,by left; decide +kernel⟩
def entries3_0 := [offset3_0_0,offset3_0_1,offset3_0_2,offset3_0_3,offset3_0_4,offset3_0_5,offset3_0_6,offset3_0_7,offset3_0_8,offset3_0_9,offset3_0_10,offset3_0_11,offset3_0_12,offset3_0_13,offset3_0_14,offset3_0_15,offset3_0_16,offset3_0_17,offset3_0_18,offset3_0_19,offset3_0_20,offset3_0_21,offset3_0_22,offset3_0_23,offset3_0_24,offset3_0_25,offset3_0_26]
def class3_0 : PairClass small3 small0 := ⟨entries3_0,by decide +kernel,by decide +kernel⟩
end HardinPairMargin
#print axioms HardinPairMargin.class3_0

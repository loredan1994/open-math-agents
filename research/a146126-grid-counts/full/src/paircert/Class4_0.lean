import paircert.Templates
import paircert.Cert00
import paircert.Cert01
import paircert.Cert02
import paircert.Cert03
import paircert.Cert04
import paircert.Cert07
import paircert.Cert08
import paircert.Cert10
namespace HardinPairMargin
open HardinLattice HardinPairCodes
def offset4_0_0 : OffsetRow small4 small0 := ⟨(-2,-1),pairRow64,by right; decide +kernel⟩
def offset4_0_1 : OffsetRow small4 small0 := ⟨(-2,0),pairRow57,by right; decide +kernel⟩
def offset4_0_2 : OffsetRow small4 small0 := ⟨(-2,1),pairRow257,by right; decide +kernel⟩
def offset4_0_3 : OffsetRow small4 small0 := ⟨(-1,-2),pairRow49,by right; decide +kernel⟩
def offset4_0_4 : OffsetRow small4 small0 := ⟨(-1,-1),pairRow41,by right; decide +kernel⟩
def offset4_0_5 : OffsetRow small4 small0 := ⟨(-1,0),pairRow34,by right; decide +kernel⟩
def offset4_0_6 : OffsetRow small4 small0 := ⟨(-1,1),pairRow249,by right; decide +kernel⟩
def offset4_0_7 : OffsetRow small4 small0 := ⟨(-1,2),pairRow329,by right; decide +kernel⟩
def offset4_0_8 : OffsetRow small4 small0 := ⟨(0,-3),pairRow26,by right; decide +kernel⟩
def offset4_0_9 : OffsetRow small4 small0 := ⟨(0,-2),pairRow18,by right; decide +kernel⟩
def offset4_0_10 : OffsetRow small4 small0 := ⟨(0,-1),pairRow10,by right; decide +kernel⟩
def offset4_0_11 : OffsetRow small4 small0 := ⟨(0,0),pairRow3,by right; decide +kernel⟩
def offset4_0_12 : OffsetRow small4 small0 := ⟨(0,1),pairRow112,by left; decide +kernel⟩
def offset4_0_13 : OffsetRow small4 small0 := ⟨(0,2),pairRow114,by left; decide +kernel⟩
def offset4_0_14 : OffsetRow small4 small0 := ⟨(0,3),pairRow116,by left; decide +kernel⟩
def offset4_0_15 : OffsetRow small4 small0 := ⟨(1,-2),pairRow336,by left; decide +kernel⟩
def offset4_0_16 : OffsetRow small4 small0 := ⟨(1,-1),pairRow267,by left; decide +kernel⟩
def offset4_0_17 : OffsetRow small4 small0 := ⟨(1,0),pairRow118,by left; decide +kernel⟩
def offset4_0_18 : OffsetRow small4 small0 := ⟨(1,1),pairRow120,by left; decide +kernel⟩
def offset4_0_19 : OffsetRow small4 small0 := ⟨(1,2),pairRow122,by left; decide +kernel⟩
def offset4_0_20 : OffsetRow small4 small0 := ⟨(1,3),pairRow124,by left; decide +kernel⟩
def offset4_0_21 : OffsetRow small4 small0 := ⟨(2,-1),pairRow269,by left; decide +kernel⟩
def offset4_0_22 : OffsetRow small4 small0 := ⟨(2,0),pairRow126,by left; decide +kernel⟩
def offset4_0_23 : OffsetRow small4 small0 := ⟨(2,1),pairRow128,by left; decide +kernel⟩
def offset4_0_24 : OffsetRow small4 small0 := ⟨(2,2),pairRow130,by left; decide +kernel⟩
def offset4_0_25 : OffsetRow small4 small0 := ⟨(3,0),pairRow132,by left; decide +kernel⟩
def offset4_0_26 : OffsetRow small4 small0 := ⟨(3,1),pairRow133,by left; decide +kernel⟩
def entries4_0 := [offset4_0_0,offset4_0_1,offset4_0_2,offset4_0_3,offset4_0_4,offset4_0_5,offset4_0_6,offset4_0_7,offset4_0_8,offset4_0_9,offset4_0_10,offset4_0_11,offset4_0_12,offset4_0_13,offset4_0_14,offset4_0_15,offset4_0_16,offset4_0_17,offset4_0_18,offset4_0_19,offset4_0_20,offset4_0_21,offset4_0_22,offset4_0_23,offset4_0_24,offset4_0_25,offset4_0_26]
def class4_0 : PairClass small4 small0 := ⟨entries4_0,by decide +kernel,by decide +kernel⟩
end HardinPairMargin
#print axioms HardinPairMargin.class4_0

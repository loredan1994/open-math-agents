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
def offset0_4_0 : OffsetRow small0 small4 := ⟨(-3,-1),pairRow133,by right; decide +kernel⟩
def offset0_4_1 : OffsetRow small0 small4 := ⟨(-3,0),pairRow132,by right; decide +kernel⟩
def offset0_4_2 : OffsetRow small0 small4 := ⟨(-2,-2),pairRow130,by right; decide +kernel⟩
def offset0_4_3 : OffsetRow small0 small4 := ⟨(-2,-1),pairRow128,by right; decide +kernel⟩
def offset0_4_4 : OffsetRow small0 small4 := ⟨(-2,0),pairRow126,by right; decide +kernel⟩
def offset0_4_5 : OffsetRow small0 small4 := ⟨(-2,1),pairRow269,by right; decide +kernel⟩
def offset0_4_6 : OffsetRow small0 small4 := ⟨(-1,-3),pairRow124,by right; decide +kernel⟩
def offset0_4_7 : OffsetRow small0 small4 := ⟨(-1,-2),pairRow122,by right; decide +kernel⟩
def offset0_4_8 : OffsetRow small0 small4 := ⟨(-1,-1),pairRow120,by right; decide +kernel⟩
def offset0_4_9 : OffsetRow small0 small4 := ⟨(-1,0),pairRow118,by right; decide +kernel⟩
def offset0_4_10 : OffsetRow small0 small4 := ⟨(-1,1),pairRow267,by right; decide +kernel⟩
def offset0_4_11 : OffsetRow small0 small4 := ⟨(-1,2),pairRow336,by right; decide +kernel⟩
def offset0_4_12 : OffsetRow small0 small4 := ⟨(0,-3),pairRow116,by right; decide +kernel⟩
def offset0_4_13 : OffsetRow small0 small4 := ⟨(0,-2),pairRow114,by right; decide +kernel⟩
def offset0_4_14 : OffsetRow small0 small4 := ⟨(0,-1),pairRow112,by right; decide +kernel⟩
def offset0_4_15 : OffsetRow small0 small4 := ⟨(0,0),pairRow3,by left; decide +kernel⟩
def offset0_4_16 : OffsetRow small0 small4 := ⟨(0,1),pairRow10,by left; decide +kernel⟩
def offset0_4_17 : OffsetRow small0 small4 := ⟨(0,2),pairRow18,by left; decide +kernel⟩
def offset0_4_18 : OffsetRow small0 small4 := ⟨(0,3),pairRow26,by left; decide +kernel⟩
def offset0_4_19 : OffsetRow small0 small4 := ⟨(1,-2),pairRow329,by left; decide +kernel⟩
def offset0_4_20 : OffsetRow small0 small4 := ⟨(1,-1),pairRow249,by left; decide +kernel⟩
def offset0_4_21 : OffsetRow small0 small4 := ⟨(1,0),pairRow34,by left; decide +kernel⟩
def offset0_4_22 : OffsetRow small0 small4 := ⟨(1,1),pairRow41,by left; decide +kernel⟩
def offset0_4_23 : OffsetRow small0 small4 := ⟨(1,2),pairRow49,by left; decide +kernel⟩
def offset0_4_24 : OffsetRow small0 small4 := ⟨(2,-1),pairRow257,by left; decide +kernel⟩
def offset0_4_25 : OffsetRow small0 small4 := ⟨(2,0),pairRow57,by left; decide +kernel⟩
def offset0_4_26 : OffsetRow small0 small4 := ⟨(2,1),pairRow64,by left; decide +kernel⟩
def entries0_4 := [offset0_4_0,offset0_4_1,offset0_4_2,offset0_4_3,offset0_4_4,offset0_4_5,offset0_4_6,offset0_4_7,offset0_4_8,offset0_4_9,offset0_4_10,offset0_4_11,offset0_4_12,offset0_4_13,offset0_4_14,offset0_4_15,offset0_4_16,offset0_4_17,offset0_4_18,offset0_4_19,offset0_4_20,offset0_4_21,offset0_4_22,offset0_4_23,offset0_4_24,offset0_4_25,offset0_4_26]
def class0_4 : PairClass small0 small4 := ⟨entries0_4,by decide +kernel,by decide +kernel⟩
end HardinPairMargin
#print axioms HardinPairMargin.class0_4

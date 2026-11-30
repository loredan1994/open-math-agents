import paircert.Templates
import paircert.Cert00
import paircert.Cert01
import paircert.Cert02
import paircert.Cert07
import paircert.Cert08
import paircert.Cert09
import paircert.Cert10
import paircert.Cert11
namespace HardinPairMargin
open HardinLattice HardinPairCodes
def offset0_7_0 : OffsetRow small0 small7 := ⟨(-3,-1),pairRow291,by right; decide +kernel⟩
def offset0_7_1 : OffsetRow small0 small7 := ⟨(-3,0),pairRow289,by right; decide +kernel⟩
def offset0_7_2 : OffsetRow small0 small7 := ⟨(-3,1),pairRow341,by right; decide +kernel⟩
def offset0_7_3 : OffsetRow small0 small7 := ⟨(-2,-2),pairRow287,by right; decide +kernel⟩
def offset0_7_4 : OffsetRow small0 small7 := ⟨(-2,-1),pairRow285,by right; decide +kernel⟩
def offset0_7_5 : OffsetRow small0 small7 := ⟨(-2,0),pairRow283,by right; decide +kernel⟩
def offset0_7_6 : OffsetRow small0 small7 := ⟨(-2,1),pairRow339,by right; decide +kernel⟩
def offset0_7_7 : OffsetRow small0 small7 := ⟨(-2,2),pairRow368,by right; decide +kernel⟩
def offset0_7_8 : OffsetRow small0 small7 := ⟨(-1,-3),pairRow281,by right; decide +kernel⟩
def offset0_7_9 : OffsetRow small0 small7 := ⟨(-1,-2),pairRow279,by right; decide +kernel⟩
def offset0_7_10 : OffsetRow small0 small7 := ⟨(-1,-1),pairRow277,by right; decide +kernel⟩
def offset0_7_11 : OffsetRow small0 small7 := ⟨(-1,0),pairRow275,by right; decide +kernel⟩
def offset0_7_12 : OffsetRow small0 small7 := ⟨(-1,1),pairRow337,by right; decide +kernel⟩
def offset0_7_13 : OffsetRow small0 small7 := ⟨(-1,2),pairRow366,by right; decide +kernel⟩
def offset0_7_14 : OffsetRow small0 small7 := ⟨(-1,3),pairRow378,by right; decide +kernel⟩
def offset0_7_15 : OffsetRow small0 small7 := ⟨(0,-3),pairRow273,by right; decide +kernel⟩
def offset0_7_16 : OffsetRow small0 small7 := ⟨(0,-2),pairRow271,by right; decide +kernel⟩
def offset0_7_17 : OffsetRow small0 small7 := ⟨(0,-1),pairRow245,by left; decide +kernel⟩
def offset0_7_18 : OffsetRow small0 small7 := ⟨(0,0),pairRow11,by left; decide +kernel⟩
def offset0_7_19 : OffsetRow small0 small7 := ⟨(0,1),pairRow19,by left; decide +kernel⟩
def offset0_7_20 : OffsetRow small0 small7 := ⟨(0,2),pairRow27,by left; decide +kernel⟩
def offset0_7_21 : OffsetRow small0 small7 := ⟨(1,-2),pairRow330,by left; decide +kernel⟩
def offset0_7_22 : OffsetRow small0 small7 := ⟨(1,-1),pairRow253,by left; decide +kernel⟩
def offset0_7_23 : OffsetRow small0 small7 := ⟨(1,0),pairRow42,by left; decide +kernel⟩
def offset0_7_24 : OffsetRow small0 small7 := ⟨(1,1),pairRow50,by left; decide +kernel⟩
def offset0_7_25 : OffsetRow small0 small7 := ⟨(2,-1),pairRow258,by left; decide +kernel⟩
def offset0_7_26 : OffsetRow small0 small7 := ⟨(2,0),pairRow65,by left; decide +kernel⟩
def entries0_7 := [offset0_7_0,offset0_7_1,offset0_7_2,offset0_7_3,offset0_7_4,offset0_7_5,offset0_7_6,offset0_7_7,offset0_7_8,offset0_7_9,offset0_7_10,offset0_7_11,offset0_7_12,offset0_7_13,offset0_7_14,offset0_7_15,offset0_7_16,offset0_7_17,offset0_7_18,offset0_7_19,offset0_7_20,offset0_7_21,offset0_7_22,offset0_7_23,offset0_7_24,offset0_7_25,offset0_7_26]
def class0_7 : PairClass small0 small7 := ⟨entries0_7,by decide +kernel,by decide +kernel⟩
end HardinPairMargin
#print axioms HardinPairMargin.class0_7

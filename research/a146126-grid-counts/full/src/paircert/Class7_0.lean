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
def offset7_0_0 : OffsetRow small7 small0 := ⟨(-2,0),pairRow65,by right; decide +kernel⟩
def offset7_0_1 : OffsetRow small7 small0 := ⟨(-2,1),pairRow258,by right; decide +kernel⟩
def offset7_0_2 : OffsetRow small7 small0 := ⟨(-1,-1),pairRow50,by right; decide +kernel⟩
def offset7_0_3 : OffsetRow small7 small0 := ⟨(-1,0),pairRow42,by right; decide +kernel⟩
def offset7_0_4 : OffsetRow small7 small0 := ⟨(-1,1),pairRow253,by right; decide +kernel⟩
def offset7_0_5 : OffsetRow small7 small0 := ⟨(-1,2),pairRow330,by right; decide +kernel⟩
def offset7_0_6 : OffsetRow small7 small0 := ⟨(0,-2),pairRow27,by right; decide +kernel⟩
def offset7_0_7 : OffsetRow small7 small0 := ⟨(0,-1),pairRow19,by right; decide +kernel⟩
def offset7_0_8 : OffsetRow small7 small0 := ⟨(0,0),pairRow11,by right; decide +kernel⟩
def offset7_0_9 : OffsetRow small7 small0 := ⟨(0,1),pairRow245,by right; decide +kernel⟩
def offset7_0_10 : OffsetRow small7 small0 := ⟨(0,2),pairRow271,by left; decide +kernel⟩
def offset7_0_11 : OffsetRow small7 small0 := ⟨(0,3),pairRow273,by left; decide +kernel⟩
def offset7_0_12 : OffsetRow small7 small0 := ⟨(1,-3),pairRow378,by left; decide +kernel⟩
def offset7_0_13 : OffsetRow small7 small0 := ⟨(1,-2),pairRow366,by left; decide +kernel⟩
def offset7_0_14 : OffsetRow small7 small0 := ⟨(1,-1),pairRow337,by left; decide +kernel⟩
def offset7_0_15 : OffsetRow small7 small0 := ⟨(1,0),pairRow275,by left; decide +kernel⟩
def offset7_0_16 : OffsetRow small7 small0 := ⟨(1,1),pairRow277,by left; decide +kernel⟩
def offset7_0_17 : OffsetRow small7 small0 := ⟨(1,2),pairRow279,by left; decide +kernel⟩
def offset7_0_18 : OffsetRow small7 small0 := ⟨(1,3),pairRow281,by left; decide +kernel⟩
def offset7_0_19 : OffsetRow small7 small0 := ⟨(2,-2),pairRow368,by left; decide +kernel⟩
def offset7_0_20 : OffsetRow small7 small0 := ⟨(2,-1),pairRow339,by left; decide +kernel⟩
def offset7_0_21 : OffsetRow small7 small0 := ⟨(2,0),pairRow283,by left; decide +kernel⟩
def offset7_0_22 : OffsetRow small7 small0 := ⟨(2,1),pairRow285,by left; decide +kernel⟩
def offset7_0_23 : OffsetRow small7 small0 := ⟨(2,2),pairRow287,by left; decide +kernel⟩
def offset7_0_24 : OffsetRow small7 small0 := ⟨(3,-1),pairRow341,by left; decide +kernel⟩
def offset7_0_25 : OffsetRow small7 small0 := ⟨(3,0),pairRow289,by left; decide +kernel⟩
def offset7_0_26 : OffsetRow small7 small0 := ⟨(3,1),pairRow291,by left; decide +kernel⟩
def entries7_0 := [offset7_0_0,offset7_0_1,offset7_0_2,offset7_0_3,offset7_0_4,offset7_0_5,offset7_0_6,offset7_0_7,offset7_0_8,offset7_0_9,offset7_0_10,offset7_0_11,offset7_0_12,offset7_0_13,offset7_0_14,offset7_0_15,offset7_0_16,offset7_0_17,offset7_0_18,offset7_0_19,offset7_0_20,offset7_0_21,offset7_0_22,offset7_0_23,offset7_0_24,offset7_0_25,offset7_0_26]
def class7_0 : PairClass small7 small0 := ⟨entries7_0,by decide +kernel,by decide +kernel⟩
end HardinPairMargin
#print axioms HardinPairMargin.class7_0

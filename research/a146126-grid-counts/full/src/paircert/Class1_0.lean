import paircert.Templates
import paircert.Cert00
import paircert.Cert01
import paircert.Cert02
import paircert.Cert04
import paircert.Cert05
import paircert.Cert06
import paircert.Cert07
import paircert.Cert09
import paircert.Cert10
import paircert.Cert11
namespace HardinPairMargin
open HardinLattice HardinPairCodes
def offset1_0_0 : OffsetRow small1 small0 := ⟨(-2,-1),pairRow66,by right; decide +kernel⟩
def offset1_0_1 : OffsetRow small1 small0 := ⟨(-2,0),pairRow58,by right; decide +kernel⟩
def offset1_0_2 : OffsetRow small1 small0 := ⟨(-1,-2),pairRow51,by right; decide +kernel⟩
def offset1_0_3 : OffsetRow small1 small0 := ⟨(-1,-1),pairRow43,by right; decide +kernel⟩
def offset1_0_4 : OffsetRow small1 small0 := ⟨(-1,0),pairRow35,by right; decide +kernel⟩
def offset1_0_5 : OffsetRow small1 small0 := ⟨(-1,1),pairRow250,by right; decide +kernel⟩
def offset1_0_6 : OffsetRow small1 small0 := ⟨(0,-3),pairRow28,by right; decide +kernel⟩
def offset1_0_7 : OffsetRow small1 small0 := ⟨(0,-2),pairRow20,by right; decide +kernel⟩
def offset1_0_8 : OffsetRow small1 small0 := ⟨(0,-1),pairRow12,by right; decide +kernel⟩
def offset1_0_9 : OffsetRow small1 small0 := ⟨(0,0),pairRow4,by right; decide +kernel⟩
def offset1_0_10 : OffsetRow small1 small0 := ⟨(0,1),pairRow138,by left; decide +kernel⟩
def offset1_0_11 : OffsetRow small1 small0 := ⟨(0,2),pairRow146,by left; decide +kernel⟩
def offset1_0_12 : OffsetRow small1 small0 := ⟨(1,-3),pairRow369,by left; decide +kernel⟩
def offset1_0_13 : OffsetRow small1 small0 := ⟨(1,-2),pairRow342,by left; decide +kernel⟩
def offset1_0_14 : OffsetRow small1 small0 := ⟨(1,-1),pairRow293,by left; decide +kernel⟩
def offset1_0_15 : OffsetRow small1 small0 := ⟨(1,0),pairRow155,by left; decide +kernel⟩
def offset1_0_16 : OffsetRow small1 small0 := ⟨(1,1),pairRow162,by left; decide +kernel⟩
def offset1_0_17 : OffsetRow small1 small0 := ⟨(1,2),pairRow170,by left; decide +kernel⟩
def offset1_0_18 : OffsetRow small1 small0 := ⟨(2,-2),pairRow350,by left; decide +kernel⟩
def offset1_0_19 : OffsetRow small1 small0 := ⟨(2,-1),pairRow301,by left; decide +kernel⟩
def offset1_0_20 : OffsetRow small1 small0 := ⟨(2,0),pairRow178,by left; decide +kernel⟩
def offset1_0_21 : OffsetRow small1 small0 := ⟨(2,1),pairRow185,by left; decide +kernel⟩
def offset1_0_22 : OffsetRow small1 small0 := ⟨(3,-1),pairRow309,by left; decide +kernel⟩
def offset1_0_23 : OffsetRow small1 small0 := ⟨(3,0),pairRow193,by left; decide +kernel⟩
def entries1_0 := [offset1_0_0,offset1_0_1,offset1_0_2,offset1_0_3,offset1_0_4,offset1_0_5,offset1_0_6,offset1_0_7,offset1_0_8,offset1_0_9,offset1_0_10,offset1_0_11,offset1_0_12,offset1_0_13,offset1_0_14,offset1_0_15,offset1_0_16,offset1_0_17,offset1_0_18,offset1_0_19,offset1_0_20,offset1_0_21,offset1_0_22,offset1_0_23]
def class1_0 : PairClass small1 small0 := ⟨entries1_0,by decide +kernel,by decide +kernel⟩
end HardinPairMargin
#print axioms HardinPairMargin.class1_0

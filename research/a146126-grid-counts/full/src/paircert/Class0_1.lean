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
def offset0_1_0 : OffsetRow small0 small1 := ⟨(-3,0),pairRow193,by right; decide +kernel⟩
def offset0_1_1 : OffsetRow small0 small1 := ⟨(-3,1),pairRow309,by right; decide +kernel⟩
def offset0_1_2 : OffsetRow small0 small1 := ⟨(-2,-1),pairRow185,by right; decide +kernel⟩
def offset0_1_3 : OffsetRow small0 small1 := ⟨(-2,0),pairRow178,by right; decide +kernel⟩
def offset0_1_4 : OffsetRow small0 small1 := ⟨(-2,1),pairRow301,by right; decide +kernel⟩
def offset0_1_5 : OffsetRow small0 small1 := ⟨(-2,2),pairRow350,by right; decide +kernel⟩
def offset0_1_6 : OffsetRow small0 small1 := ⟨(-1,-2),pairRow170,by right; decide +kernel⟩
def offset0_1_7 : OffsetRow small0 small1 := ⟨(-1,-1),pairRow162,by right; decide +kernel⟩
def offset0_1_8 : OffsetRow small0 small1 := ⟨(-1,0),pairRow155,by right; decide +kernel⟩
def offset0_1_9 : OffsetRow small0 small1 := ⟨(-1,1),pairRow293,by right; decide +kernel⟩
def offset0_1_10 : OffsetRow small0 small1 := ⟨(-1,2),pairRow342,by right; decide +kernel⟩
def offset0_1_11 : OffsetRow small0 small1 := ⟨(-1,3),pairRow369,by right; decide +kernel⟩
def offset0_1_12 : OffsetRow small0 small1 := ⟨(0,-2),pairRow146,by right; decide +kernel⟩
def offset0_1_13 : OffsetRow small0 small1 := ⟨(0,-1),pairRow138,by right; decide +kernel⟩
def offset0_1_14 : OffsetRow small0 small1 := ⟨(0,0),pairRow4,by left; decide +kernel⟩
def offset0_1_15 : OffsetRow small0 small1 := ⟨(0,1),pairRow12,by left; decide +kernel⟩
def offset0_1_16 : OffsetRow small0 small1 := ⟨(0,2),pairRow20,by left; decide +kernel⟩
def offset0_1_17 : OffsetRow small0 small1 := ⟨(0,3),pairRow28,by left; decide +kernel⟩
def offset0_1_18 : OffsetRow small0 small1 := ⟨(1,-1),pairRow250,by left; decide +kernel⟩
def offset0_1_19 : OffsetRow small0 small1 := ⟨(1,0),pairRow35,by left; decide +kernel⟩
def offset0_1_20 : OffsetRow small0 small1 := ⟨(1,1),pairRow43,by left; decide +kernel⟩
def offset0_1_21 : OffsetRow small0 small1 := ⟨(1,2),pairRow51,by left; decide +kernel⟩
def offset0_1_22 : OffsetRow small0 small1 := ⟨(2,0),pairRow58,by left; decide +kernel⟩
def offset0_1_23 : OffsetRow small0 small1 := ⟨(2,1),pairRow66,by left; decide +kernel⟩
def entries0_1 := [offset0_1_0,offset0_1_1,offset0_1_2,offset0_1_3,offset0_1_4,offset0_1_5,offset0_1_6,offset0_1_7,offset0_1_8,offset0_1_9,offset0_1_10,offset0_1_11,offset0_1_12,offset0_1_13,offset0_1_14,offset0_1_15,offset0_1_16,offset0_1_17,offset0_1_18,offset0_1_19,offset0_1_20,offset0_1_21,offset0_1_22,offset0_1_23]
def class0_1 : PairClass small0 small1 := ⟨entries0_1,by decide +kernel,by decide +kernel⟩
end HardinPairMargin
#print axioms HardinPairMargin.class0_1

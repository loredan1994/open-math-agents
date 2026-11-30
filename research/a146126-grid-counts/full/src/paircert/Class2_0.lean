import paircert.Templates
import paircert.Cert00
import paircert.Cert01
import paircert.Cert02
import paircert.Cert07
import paircert.Cert08
import paircert.Cert10
import paircert.Cert11
namespace HardinPairMargin
open HardinLattice HardinPairCodes
def offset2_0_0 : OffsetRow small2 small0 := ⟨(-2,-1),pairRow62,by right; decide +kernel⟩
def offset2_0_1 : OffsetRow small2 small0 := ⟨(-2,0),pairRow55,by right; decide +kernel⟩
def offset2_0_2 : OffsetRow small2 small0 := ⟨(-2,1),pairRow255,by right; decide +kernel⟩
def offset2_0_3 : OffsetRow small2 small0 := ⟨(-2,2),pairRow331,by right; decide +kernel⟩
def offset2_0_4 : OffsetRow small2 small0 := ⟨(-1,-2),pairRow47,by right; decide +kernel⟩
def offset2_0_5 : OffsetRow small2 small0 := ⟨(-1,-1),pairRow39,by right; decide +kernel⟩
def offset2_0_6 : OffsetRow small2 small0 := ⟨(-1,0),pairRow32,by right; decide +kernel⟩
def offset2_0_7 : OffsetRow small2 small0 := ⟨(-1,1),pairRow247,by right; decide +kernel⟩
def offset2_0_8 : OffsetRow small2 small0 := ⟨(-1,2),pairRow327,by right; decide +kernel⟩
def offset2_0_9 : OffsetRow small2 small0 := ⟨(-1,3),pairRow364,by right; decide +kernel⟩
def offset2_0_10 : OffsetRow small2 small0 := ⟨(0,-3),pairRow24,by right; decide +kernel⟩
def offset2_0_11 : OffsetRow small2 small0 := ⟨(0,-2),pairRow16,by right; decide +kernel⟩
def offset2_0_12 : OffsetRow small2 small0 := ⟨(0,-1),pairRow8,by right; decide +kernel⟩
def offset2_0_13 : OffsetRow small2 small0 := ⟨(0,0),pairRow1,by right; decide +kernel⟩
def offset2_0_14 : OffsetRow small2 small0 := ⟨(0,1),pairRow70,by left; decide +kernel⟩
def offset2_0_15 : OffsetRow small2 small0 := ⟨(0,2),pairRow72,by left; decide +kernel⟩
def offset2_0_16 : OffsetRow small2 small0 := ⟨(0,3),pairRow74,by left; decide +kernel⟩
def offset2_0_17 : OffsetRow small2 small0 := ⟨(0,4),pairRow76,by left; decide +kernel⟩
def offset2_0_18 : OffsetRow small2 small0 := ⟨(1,-2),pairRow332,by left; decide +kernel⟩
def offset2_0_19 : OffsetRow small2 small0 := ⟨(1,-1),pairRow259,by left; decide +kernel⟩
def offset2_0_20 : OffsetRow small2 small0 := ⟨(1,0),pairRow78,by left; decide +kernel⟩
def offset2_0_21 : OffsetRow small2 small0 := ⟨(1,1),pairRow80,by left; decide +kernel⟩
def offset2_0_22 : OffsetRow small2 small0 := ⟨(1,2),pairRow82,by left; decide +kernel⟩
def offset2_0_23 : OffsetRow small2 small0 := ⟨(1,3),pairRow84,by left; decide +kernel⟩
def offset2_0_24 : OffsetRow small2 small0 := ⟨(2,-1),pairRow261,by left; decide +kernel⟩
def offset2_0_25 : OffsetRow small2 small0 := ⟨(2,0),pairRow86,by left; decide +kernel⟩
def offset2_0_26 : OffsetRow small2 small0 := ⟨(2,1),pairRow88,by left; decide +kernel⟩
def offset2_0_27 : OffsetRow small2 small0 := ⟨(2,2),pairRow90,by left; decide +kernel⟩
def entries2_0 := [offset2_0_0,offset2_0_1,offset2_0_2,offset2_0_3,offset2_0_4,offset2_0_5,offset2_0_6,offset2_0_7,offset2_0_8,offset2_0_9,offset2_0_10,offset2_0_11,offset2_0_12,offset2_0_13,offset2_0_14,offset2_0_15,offset2_0_16,offset2_0_17,offset2_0_18,offset2_0_19,offset2_0_20,offset2_0_21,offset2_0_22,offset2_0_23,offset2_0_24,offset2_0_25,offset2_0_26,offset2_0_27]
def class2_0 : PairClass small2 small0 := ⟨entries2_0,by decide +kernel,by decide +kernel⟩
end HardinPairMargin
#print axioms HardinPairMargin.class2_0

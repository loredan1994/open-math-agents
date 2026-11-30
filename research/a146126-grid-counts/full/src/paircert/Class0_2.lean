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
def offset0_2_0 : OffsetRow small0 small2 := ⟨(-2,-2),pairRow90,by right; decide +kernel⟩
def offset0_2_1 : OffsetRow small0 small2 := ⟨(-2,-1),pairRow88,by right; decide +kernel⟩
def offset0_2_2 : OffsetRow small0 small2 := ⟨(-2,0),pairRow86,by right; decide +kernel⟩
def offset0_2_3 : OffsetRow small0 small2 := ⟨(-2,1),pairRow261,by right; decide +kernel⟩
def offset0_2_4 : OffsetRow small0 small2 := ⟨(-1,-3),pairRow84,by right; decide +kernel⟩
def offset0_2_5 : OffsetRow small0 small2 := ⟨(-1,-2),pairRow82,by right; decide +kernel⟩
def offset0_2_6 : OffsetRow small0 small2 := ⟨(-1,-1),pairRow80,by right; decide +kernel⟩
def offset0_2_7 : OffsetRow small0 small2 := ⟨(-1,0),pairRow78,by right; decide +kernel⟩
def offset0_2_8 : OffsetRow small0 small2 := ⟨(-1,1),pairRow259,by right; decide +kernel⟩
def offset0_2_9 : OffsetRow small0 small2 := ⟨(-1,2),pairRow332,by right; decide +kernel⟩
def offset0_2_10 : OffsetRow small0 small2 := ⟨(0,-4),pairRow76,by right; decide +kernel⟩
def offset0_2_11 : OffsetRow small0 small2 := ⟨(0,-3),pairRow74,by right; decide +kernel⟩
def offset0_2_12 : OffsetRow small0 small2 := ⟨(0,-2),pairRow72,by right; decide +kernel⟩
def offset0_2_13 : OffsetRow small0 small2 := ⟨(0,-1),pairRow70,by right; decide +kernel⟩
def offset0_2_14 : OffsetRow small0 small2 := ⟨(0,0),pairRow1,by left; decide +kernel⟩
def offset0_2_15 : OffsetRow small0 small2 := ⟨(0,1),pairRow8,by left; decide +kernel⟩
def offset0_2_16 : OffsetRow small0 small2 := ⟨(0,2),pairRow16,by left; decide +kernel⟩
def offset0_2_17 : OffsetRow small0 small2 := ⟨(0,3),pairRow24,by left; decide +kernel⟩
def offset0_2_18 : OffsetRow small0 small2 := ⟨(1,-3),pairRow364,by left; decide +kernel⟩
def offset0_2_19 : OffsetRow small0 small2 := ⟨(1,-2),pairRow327,by left; decide +kernel⟩
def offset0_2_20 : OffsetRow small0 small2 := ⟨(1,-1),pairRow247,by left; decide +kernel⟩
def offset0_2_21 : OffsetRow small0 small2 := ⟨(1,0),pairRow32,by left; decide +kernel⟩
def offset0_2_22 : OffsetRow small0 small2 := ⟨(1,1),pairRow39,by left; decide +kernel⟩
def offset0_2_23 : OffsetRow small0 small2 := ⟨(1,2),pairRow47,by left; decide +kernel⟩
def offset0_2_24 : OffsetRow small0 small2 := ⟨(2,-2),pairRow331,by left; decide +kernel⟩
def offset0_2_25 : OffsetRow small0 small2 := ⟨(2,-1),pairRow255,by left; decide +kernel⟩
def offset0_2_26 : OffsetRow small0 small2 := ⟨(2,0),pairRow55,by left; decide +kernel⟩
def offset0_2_27 : OffsetRow small0 small2 := ⟨(2,1),pairRow62,by left; decide +kernel⟩
def entries0_2 := [offset0_2_0,offset0_2_1,offset0_2_2,offset0_2_3,offset0_2_4,offset0_2_5,offset0_2_6,offset0_2_7,offset0_2_8,offset0_2_9,offset0_2_10,offset0_2_11,offset0_2_12,offset0_2_13,offset0_2_14,offset0_2_15,offset0_2_16,offset0_2_17,offset0_2_18,offset0_2_19,offset0_2_20,offset0_2_21,offset0_2_22,offset0_2_23,offset0_2_24,offset0_2_25,offset0_2_26,offset0_2_27]
def class0_2 : PairClass small0 small2 := ⟨entries0_2,by decide +kernel,by decide +kernel⟩
end HardinPairMargin
#print axioms HardinPairMargin.class0_2

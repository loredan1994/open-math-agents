import paircert.Templates
import paircert.Cert00
import paircert.Cert01
import paircert.Cert07
import paircert.Cert10
namespace HardinPairMargin
open HardinLattice HardinPairCodes
def offset0_0_0 : OffsetRow small0 small0 := ⟨(-2,-1),pairRow61,by right; decide +kernel⟩
def offset0_0_1 : OffsetRow small0 small0 := ⟨(-2,0),pairRow54,by right; decide +kernel⟩
def offset0_0_2 : OffsetRow small0 small0 := ⟨(-2,1),pairRow254,by right; decide +kernel⟩
def offset0_0_3 : OffsetRow small0 small0 := ⟨(-1,-2),pairRow46,by right; decide +kernel⟩
def offset0_0_4 : OffsetRow small0 small0 := ⟨(-1,-1),pairRow38,by right; decide +kernel⟩
def offset0_0_5 : OffsetRow small0 small0 := ⟨(-1,0),pairRow31,by right; decide +kernel⟩
def offset0_0_6 : OffsetRow small0 small0 := ⟨(-1,1),pairRow246,by right; decide +kernel⟩
def offset0_0_7 : OffsetRow small0 small0 := ⟨(-1,2),pairRow326,by right; decide +kernel⟩
def offset0_0_8 : OffsetRow small0 small0 := ⟨(0,-3),pairRow23,by right; decide +kernel⟩
def offset0_0_9 : OffsetRow small0 small0 := ⟨(0,-2),pairRow15,by right; decide +kernel⟩
def offset0_0_10 : OffsetRow small0 small0 := ⟨(0,-1),pairRow7,by right; decide +kernel⟩
def offset0_0_11 : OffsetRow small0 small0 := ⟨(0,0),pairRow0,by left; decide +kernel⟩
def offset0_0_12 : OffsetRow small0 small0 := ⟨(0,1),pairRow7,by left; decide +kernel⟩
def offset0_0_13 : OffsetRow small0 small0 := ⟨(0,2),pairRow15,by left; decide +kernel⟩
def offset0_0_14 : OffsetRow small0 small0 := ⟨(0,3),pairRow23,by left; decide +kernel⟩
def offset0_0_15 : OffsetRow small0 small0 := ⟨(1,-2),pairRow326,by left; decide +kernel⟩
def offset0_0_16 : OffsetRow small0 small0 := ⟨(1,-1),pairRow246,by left; decide +kernel⟩
def offset0_0_17 : OffsetRow small0 small0 := ⟨(1,0),pairRow31,by left; decide +kernel⟩
def offset0_0_18 : OffsetRow small0 small0 := ⟨(1,1),pairRow38,by left; decide +kernel⟩
def offset0_0_19 : OffsetRow small0 small0 := ⟨(1,2),pairRow46,by left; decide +kernel⟩
def offset0_0_20 : OffsetRow small0 small0 := ⟨(2,-1),pairRow254,by left; decide +kernel⟩
def offset0_0_21 : OffsetRow small0 small0 := ⟨(2,0),pairRow54,by left; decide +kernel⟩
def offset0_0_22 : OffsetRow small0 small0 := ⟨(2,1),pairRow61,by left; decide +kernel⟩
def entries0_0 := [offset0_0_0,offset0_0_1,offset0_0_2,offset0_0_3,offset0_0_4,offset0_0_5,offset0_0_6,offset0_0_7,offset0_0_8,offset0_0_9,offset0_0_10,offset0_0_11,offset0_0_12,offset0_0_13,offset0_0_14,offset0_0_15,offset0_0_16,offset0_0_17,offset0_0_18,offset0_0_19,offset0_0_20,offset0_0_21,offset0_0_22]
def class0_0 : PairClass small0 small0 := ⟨entries0_0,by decide +kernel,by decide +kernel⟩
end HardinPairMargin
#print axioms HardinPairMargin.class0_0

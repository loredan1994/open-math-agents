import paircert.Templates
import paircert.Cert00
import paircert.Cert01
import paircert.Cert02
import paircert.Cert06
import paircert.Cert07
import paircert.Cert09
import paircert.Cert10
import paircert.Cert11
namespace HardinPairMargin
open HardinLattice HardinPairCodes
def offset0_6_0 : OffsetRow small0 small6 := ⟨(-4,0),pairRow243,by right; decide +kernel⟩
def offset0_6_1 : OffsetRow small0 small6 := ⟨(-4,1),pairRow325,by right; decide +kernel⟩
def offset0_6_2 : OffsetRow small0 small6 := ⟨(-3,-1),pairRow241,by right; decide +kernel⟩
def offset0_6_3 : OffsetRow small0 small6 := ⟨(-3,0),pairRow239,by right; decide +kernel⟩
def offset0_6_4 : OffsetRow small0 small6 := ⟨(-3,1),pairRow323,by right; decide +kernel⟩
def offset0_6_5 : OffsetRow small0 small6 := ⟨(-3,2),pairRow363,by right; decide +kernel⟩
def offset0_6_6 : OffsetRow small0 small6 := ⟨(-2,-2),pairRow237,by right; decide +kernel⟩
def offset0_6_7 : OffsetRow small0 small6 := ⟨(-2,-1),pairRow235,by right; decide +kernel⟩
def offset0_6_8 : OffsetRow small0 small6 := ⟨(-2,0),pairRow233,by right; decide +kernel⟩
def offset0_6_9 : OffsetRow small0 small6 := ⟨(-2,1),pairRow321,by right; decide +kernel⟩
def offset0_6_10 : OffsetRow small0 small6 := ⟨(-2,2),pairRow361,by right; decide +kernel⟩
def offset0_6_11 : OffsetRow small0 small6 := ⟨(-2,3),pairRow377,by right; decide +kernel⟩
def offset0_6_12 : OffsetRow small0 small6 := ⟨(-1,-2),pairRow231,by right; decide +kernel⟩
def offset0_6_13 : OffsetRow small0 small6 := ⟨(-1,-1),pairRow229,by right; decide +kernel⟩
def offset0_6_14 : OffsetRow small0 small6 := ⟨(-1,0),pairRow227,by right; decide +kernel⟩
def offset0_6_15 : OffsetRow small0 small6 := ⟨(-1,1),pairRow319,by right; decide +kernel⟩
def offset0_6_16 : OffsetRow small0 small6 := ⟨(-1,2),pairRow359,by right; decide +kernel⟩
def offset0_6_17 : OffsetRow small0 small6 := ⟨(-1,3),pairRow376,by right; decide +kernel⟩
def offset0_6_18 : OffsetRow small0 small6 := ⟨(0,-2),pairRow225,by right; decide +kernel⟩
def offset0_6_19 : OffsetRow small0 small6 := ⟨(0,-1),pairRow223,by right; decide +kernel⟩
def offset0_6_20 : OffsetRow small0 small6 := ⟨(0,0),pairRow6,by left; decide +kernel⟩
def offset0_6_21 : OffsetRow small0 small6 := ⟨(0,1),pairRow14,by left; decide +kernel⟩
def offset0_6_22 : OffsetRow small0 small6 := ⟨(0,2),pairRow22,by left; decide +kernel⟩
def offset0_6_23 : OffsetRow small0 small6 := ⟨(0,3),pairRow30,by left; decide +kernel⟩
def offset0_6_24 : OffsetRow small0 small6 := ⟨(1,-1),pairRow252,by left; decide +kernel⟩
def offset0_6_25 : OffsetRow small0 small6 := ⟨(1,0),pairRow37,by left; decide +kernel⟩
def offset0_6_26 : OffsetRow small0 small6 := ⟨(1,1),pairRow45,by left; decide +kernel⟩
def offset0_6_27 : OffsetRow small0 small6 := ⟨(1,2),pairRow53,by left; decide +kernel⟩
def offset0_6_28 : OffsetRow small0 small6 := ⟨(2,0),pairRow60,by left; decide +kernel⟩
def offset0_6_29 : OffsetRow small0 small6 := ⟨(2,1),pairRow68,by left; decide +kernel⟩
def entries0_6 := [offset0_6_0,offset0_6_1,offset0_6_2,offset0_6_3,offset0_6_4,offset0_6_5,offset0_6_6,offset0_6_7,offset0_6_8,offset0_6_9,offset0_6_10,offset0_6_11,offset0_6_12,offset0_6_13,offset0_6_14,offset0_6_15,offset0_6_16,offset0_6_17,offset0_6_18,offset0_6_19,offset0_6_20,offset0_6_21,offset0_6_22,offset0_6_23,offset0_6_24,offset0_6_25,offset0_6_26,offset0_6_27,offset0_6_28,offset0_6_29]
def class0_6 : PairClass small0 small6 := ⟨entries0_6,by decide +kernel,by decide +kernel⟩
end HardinPairMargin
#print axioms HardinPairMargin.class0_6

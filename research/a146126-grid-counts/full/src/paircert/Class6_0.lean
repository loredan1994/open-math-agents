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
def offset6_0_0 : OffsetRow small6 small0 := ⟨(-2,-1),pairRow68,by right; decide +kernel⟩
def offset6_0_1 : OffsetRow small6 small0 := ⟨(-2,0),pairRow60,by right; decide +kernel⟩
def offset6_0_2 : OffsetRow small6 small0 := ⟨(-1,-2),pairRow53,by right; decide +kernel⟩
def offset6_0_3 : OffsetRow small6 small0 := ⟨(-1,-1),pairRow45,by right; decide +kernel⟩
def offset6_0_4 : OffsetRow small6 small0 := ⟨(-1,0),pairRow37,by right; decide +kernel⟩
def offset6_0_5 : OffsetRow small6 small0 := ⟨(-1,1),pairRow252,by right; decide +kernel⟩
def offset6_0_6 : OffsetRow small6 small0 := ⟨(0,-3),pairRow30,by right; decide +kernel⟩
def offset6_0_7 : OffsetRow small6 small0 := ⟨(0,-2),pairRow22,by right; decide +kernel⟩
def offset6_0_8 : OffsetRow small6 small0 := ⟨(0,-1),pairRow14,by right; decide +kernel⟩
def offset6_0_9 : OffsetRow small6 small0 := ⟨(0,0),pairRow6,by right; decide +kernel⟩
def offset6_0_10 : OffsetRow small6 small0 := ⟨(0,1),pairRow223,by left; decide +kernel⟩
def offset6_0_11 : OffsetRow small6 small0 := ⟨(0,2),pairRow225,by left; decide +kernel⟩
def offset6_0_12 : OffsetRow small6 small0 := ⟨(1,-3),pairRow376,by left; decide +kernel⟩
def offset6_0_13 : OffsetRow small6 small0 := ⟨(1,-2),pairRow359,by left; decide +kernel⟩
def offset6_0_14 : OffsetRow small6 small0 := ⟨(1,-1),pairRow319,by left; decide +kernel⟩
def offset6_0_15 : OffsetRow small6 small0 := ⟨(1,0),pairRow227,by left; decide +kernel⟩
def offset6_0_16 : OffsetRow small6 small0 := ⟨(1,1),pairRow229,by left; decide +kernel⟩
def offset6_0_17 : OffsetRow small6 small0 := ⟨(1,2),pairRow231,by left; decide +kernel⟩
def offset6_0_18 : OffsetRow small6 small0 := ⟨(2,-3),pairRow377,by left; decide +kernel⟩
def offset6_0_19 : OffsetRow small6 small0 := ⟨(2,-2),pairRow361,by left; decide +kernel⟩
def offset6_0_20 : OffsetRow small6 small0 := ⟨(2,-1),pairRow321,by left; decide +kernel⟩
def offset6_0_21 : OffsetRow small6 small0 := ⟨(2,0),pairRow233,by left; decide +kernel⟩
def offset6_0_22 : OffsetRow small6 small0 := ⟨(2,1),pairRow235,by left; decide +kernel⟩
def offset6_0_23 : OffsetRow small6 small0 := ⟨(2,2),pairRow237,by left; decide +kernel⟩
def offset6_0_24 : OffsetRow small6 small0 := ⟨(3,-2),pairRow363,by left; decide +kernel⟩
def offset6_0_25 : OffsetRow small6 small0 := ⟨(3,-1),pairRow323,by left; decide +kernel⟩
def offset6_0_26 : OffsetRow small6 small0 := ⟨(3,0),pairRow239,by left; decide +kernel⟩
def offset6_0_27 : OffsetRow small6 small0 := ⟨(3,1),pairRow241,by left; decide +kernel⟩
def offset6_0_28 : OffsetRow small6 small0 := ⟨(4,-1),pairRow325,by left; decide +kernel⟩
def offset6_0_29 : OffsetRow small6 small0 := ⟨(4,0),pairRow243,by left; decide +kernel⟩
def entries6_0 := [offset6_0_0,offset6_0_1,offset6_0_2,offset6_0_3,offset6_0_4,offset6_0_5,offset6_0_6,offset6_0_7,offset6_0_8,offset6_0_9,offset6_0_10,offset6_0_11,offset6_0_12,offset6_0_13,offset6_0_14,offset6_0_15,offset6_0_16,offset6_0_17,offset6_0_18,offset6_0_19,offset6_0_20,offset6_0_21,offset6_0_22,offset6_0_23,offset6_0_24,offset6_0_25,offset6_0_26,offset6_0_27,offset6_0_28,offset6_0_29]
def class6_0 : PairClass small6 small0 := ⟨entries6_0,by decide +kernel,by decide +kernel⟩
end HardinPairMargin
#print axioms HardinPairMargin.class6_0

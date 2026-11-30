import paircert.Templates
import paircert.Cert04
import paircert.Cert05
import paircert.Cert08
import paircert.Cert09
import paircert.Cert10
import paircert.Cert11
namespace HardinPairMargin
open HardinLattice HardinPairCodes
def offset1_7_0 : OffsetRow small1 small7 := ⟨(-3,-1),pairRow292,by right; decide +kernel⟩
def offset1_7_1 : OffsetRow small1 small7 := ⟨(-3,0),pairRow290,by right; decide +kernel⟩
def offset1_7_2 : OffsetRow small1 small7 := ⟨(-2,-2),pairRow288,by right; decide +kernel⟩
def offset1_7_3 : OffsetRow small1 small7 := ⟨(-2,-1),pairRow286,by right; decide +kernel⟩
def offset1_7_4 : OffsetRow small1 small7 := ⟨(-2,0),pairRow284,by right; decide +kernel⟩
def offset1_7_5 : OffsetRow small1 small7 := ⟨(-2,1),pairRow340,by right; decide +kernel⟩
def offset1_7_6 : OffsetRow small1 small7 := ⟨(-1,-3),pairRow282,by right; decide +kernel⟩
def offset1_7_7 : OffsetRow small1 small7 := ⟨(-1,-2),pairRow280,by right; decide +kernel⟩
def offset1_7_8 : OffsetRow small1 small7 := ⟨(-1,-1),pairRow278,by right; decide +kernel⟩
def offset1_7_9 : OffsetRow small1 small7 := ⟨(-1,0),pairRow276,by right; decide +kernel⟩
def offset1_7_10 : OffsetRow small1 small7 := ⟨(-1,1),pairRow338,by right; decide +kernel⟩
def offset1_7_11 : OffsetRow small1 small7 := ⟨(-1,2),pairRow367,by right; decide +kernel⟩
def offset1_7_12 : OffsetRow small1 small7 := ⟨(0,-3),pairRow274,by right; decide +kernel⟩
def offset1_7_13 : OffsetRow small1 small7 := ⟨(0,-2),pairRow272,by right; decide +kernel⟩
def offset1_7_14 : OffsetRow small1 small7 := ⟨(0,-1),pairRow270,by right; decide +kernel⟩
def offset1_7_15 : OffsetRow small1 small7 := ⟨(0,0),pairRow142,by left; decide +kernel⟩
def offset1_7_16 : OffsetRow small1 small7 := ⟨(0,1),pairRow150,by left; decide +kernel⟩
def offset1_7_17 : OffsetRow small1 small7 := ⟨(0,2),pairRow154,by left; decide +kernel⟩
def offset1_7_18 : OffsetRow small1 small7 := ⟨(1,-3),pairRow373,by left; decide +kernel⟩
def offset1_7_19 : OffsetRow small1 small7 := ⟨(1,-2),pairRow349,by left; decide +kernel⟩
def offset1_7_20 : OffsetRow small1 small7 := ⟨(1,-1),pairRow300,by left; decide +kernel⟩
def offset1_7_21 : OffsetRow small1 small7 := ⟨(1,0),pairRow166,by left; decide +kernel⟩
def offset1_7_22 : OffsetRow small1 small7 := ⟨(1,1),pairRow174,by left; decide +kernel⟩
def offset1_7_23 : OffsetRow small1 small7 := ⟨(2,-2),pairRow354,by left; decide +kernel⟩
def offset1_7_24 : OffsetRow small1 small7 := ⟨(2,-1),pairRow308,by left; decide +kernel⟩
def offset1_7_25 : OffsetRow small1 small7 := ⟨(2,0),pairRow189,by left; decide +kernel⟩
def offset1_7_26 : OffsetRow small1 small7 := ⟨(3,-1),pairRow313,by left; decide +kernel⟩
def entries1_7 := [offset1_7_0,offset1_7_1,offset1_7_2,offset1_7_3,offset1_7_4,offset1_7_5,offset1_7_6,offset1_7_7,offset1_7_8,offset1_7_9,offset1_7_10,offset1_7_11,offset1_7_12,offset1_7_13,offset1_7_14,offset1_7_15,offset1_7_16,offset1_7_17,offset1_7_18,offset1_7_19,offset1_7_20,offset1_7_21,offset1_7_22,offset1_7_23,offset1_7_24,offset1_7_25,offset1_7_26]
def class1_7 : PairClass small1 small7 := ⟨entries1_7,by decide +kernel,by decide +kernel⟩
end HardinPairMargin
#print axioms HardinPairMargin.class1_7

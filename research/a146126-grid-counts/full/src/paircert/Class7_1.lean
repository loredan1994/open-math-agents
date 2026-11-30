import paircert.Templates
import paircert.Cert04
import paircert.Cert05
import paircert.Cert08
import paircert.Cert09
import paircert.Cert10
import paircert.Cert11
namespace HardinPairMargin
open HardinLattice HardinPairCodes
def offset7_1_0 : OffsetRow small7 small1 := ⟨(-3,1),pairRow313,by right; decide +kernel⟩
def offset7_1_1 : OffsetRow small7 small1 := ⟨(-2,0),pairRow189,by right; decide +kernel⟩
def offset7_1_2 : OffsetRow small7 small1 := ⟨(-2,1),pairRow308,by right; decide +kernel⟩
def offset7_1_3 : OffsetRow small7 small1 := ⟨(-2,2),pairRow354,by right; decide +kernel⟩
def offset7_1_4 : OffsetRow small7 small1 := ⟨(-1,-1),pairRow174,by right; decide +kernel⟩
def offset7_1_5 : OffsetRow small7 small1 := ⟨(-1,0),pairRow166,by right; decide +kernel⟩
def offset7_1_6 : OffsetRow small7 small1 := ⟨(-1,1),pairRow300,by right; decide +kernel⟩
def offset7_1_7 : OffsetRow small7 small1 := ⟨(-1,2),pairRow349,by right; decide +kernel⟩
def offset7_1_8 : OffsetRow small7 small1 := ⟨(-1,3),pairRow373,by right; decide +kernel⟩
def offset7_1_9 : OffsetRow small7 small1 := ⟨(0,-2),pairRow154,by right; decide +kernel⟩
def offset7_1_10 : OffsetRow small7 small1 := ⟨(0,-1),pairRow150,by right; decide +kernel⟩
def offset7_1_11 : OffsetRow small7 small1 := ⟨(0,0),pairRow142,by right; decide +kernel⟩
def offset7_1_12 : OffsetRow small7 small1 := ⟨(0,1),pairRow270,by left; decide +kernel⟩
def offset7_1_13 : OffsetRow small7 small1 := ⟨(0,2),pairRow272,by left; decide +kernel⟩
def offset7_1_14 : OffsetRow small7 small1 := ⟨(0,3),pairRow274,by left; decide +kernel⟩
def offset7_1_15 : OffsetRow small7 small1 := ⟨(1,-2),pairRow367,by left; decide +kernel⟩
def offset7_1_16 : OffsetRow small7 small1 := ⟨(1,-1),pairRow338,by left; decide +kernel⟩
def offset7_1_17 : OffsetRow small7 small1 := ⟨(1,0),pairRow276,by left; decide +kernel⟩
def offset7_1_18 : OffsetRow small7 small1 := ⟨(1,1),pairRow278,by left; decide +kernel⟩
def offset7_1_19 : OffsetRow small7 small1 := ⟨(1,2),pairRow280,by left; decide +kernel⟩
def offset7_1_20 : OffsetRow small7 small1 := ⟨(1,3),pairRow282,by left; decide +kernel⟩
def offset7_1_21 : OffsetRow small7 small1 := ⟨(2,-1),pairRow340,by left; decide +kernel⟩
def offset7_1_22 : OffsetRow small7 small1 := ⟨(2,0),pairRow284,by left; decide +kernel⟩
def offset7_1_23 : OffsetRow small7 small1 := ⟨(2,1),pairRow286,by left; decide +kernel⟩
def offset7_1_24 : OffsetRow small7 small1 := ⟨(2,2),pairRow288,by left; decide +kernel⟩
def offset7_1_25 : OffsetRow small7 small1 := ⟨(3,0),pairRow290,by left; decide +kernel⟩
def offset7_1_26 : OffsetRow small7 small1 := ⟨(3,1),pairRow292,by left; decide +kernel⟩
def entries7_1 := [offset7_1_0,offset7_1_1,offset7_1_2,offset7_1_3,offset7_1_4,offset7_1_5,offset7_1_6,offset7_1_7,offset7_1_8,offset7_1_9,offset7_1_10,offset7_1_11,offset7_1_12,offset7_1_13,offset7_1_14,offset7_1_15,offset7_1_16,offset7_1_17,offset7_1_18,offset7_1_19,offset7_1_20,offset7_1_21,offset7_1_22,offset7_1_23,offset7_1_24,offset7_1_25,offset7_1_26]
def class7_1 : PairClass small7 small1 := ⟨entries7_1,by decide +kernel,by decide +kernel⟩
end HardinPairMargin
#print axioms HardinPairMargin.class7_1

import paircert.Templates
import paircert.Cert03
import paircert.Cert04
import paircert.Cert05
import paircert.Cert06
import paircert.Cert08
import paircert.Cert09
import paircert.Cert10
import paircert.Cert11
namespace HardinPairMargin
open HardinLattice HardinPairCodes
def offset1_4_0 : OffsetRow small1 small4 := ⟨(-3,-1),pairRow134,by right; decide +kernel⟩
def offset1_4_1 : OffsetRow small1 small4 := ⟨(-2,-2),pairRow131,by right; decide +kernel⟩
def offset1_4_2 : OffsetRow small1 small4 := ⟨(-2,-1),pairRow129,by right; decide +kernel⟩
def offset1_4_3 : OffsetRow small1 small4 := ⟨(-2,0),pairRow127,by right; decide +kernel⟩
def offset1_4_4 : OffsetRow small1 small4 := ⟨(-1,-3),pairRow125,by right; decide +kernel⟩
def offset1_4_5 : OffsetRow small1 small4 := ⟨(-1,-2),pairRow123,by right; decide +kernel⟩
def offset1_4_6 : OffsetRow small1 small4 := ⟨(-1,-1),pairRow121,by right; decide +kernel⟩
def offset1_4_7 : OffsetRow small1 small4 := ⟨(-1,0),pairRow119,by right; decide +kernel⟩
def offset1_4_8 : OffsetRow small1 small4 := ⟨(-1,1),pairRow268,by right; decide +kernel⟩
def offset1_4_9 : OffsetRow small1 small4 := ⟨(0,-3),pairRow117,by right; decide +kernel⟩
def offset1_4_10 : OffsetRow small1 small4 := ⟨(0,-2),pairRow115,by right; decide +kernel⟩
def offset1_4_11 : OffsetRow small1 small4 := ⟨(0,-1),pairRow113,by right; decide +kernel⟩
def offset1_4_12 : OffsetRow small1 small4 := ⟨(0,0),pairRow111,by right; decide +kernel⟩
def offset1_4_13 : OffsetRow small1 small4 := ⟨(0,1),pairRow141,by left; decide +kernel⟩
def offset1_4_14 : OffsetRow small1 small4 := ⟨(0,2),pairRow149,by left; decide +kernel⟩
def offset1_4_15 : OffsetRow small1 small4 := ⟨(1,-3),pairRow372,by left; decide +kernel⟩
def offset1_4_16 : OffsetRow small1 small4 := ⟨(1,-2),pairRow345,by left; decide +kernel⟩
def offset1_4_17 : OffsetRow small1 small4 := ⟨(1,-1),pairRow296,by left; decide +kernel⟩
def offset1_4_18 : OffsetRow small1 small4 := ⟨(1,0),pairRow158,by left; decide +kernel⟩
def offset1_4_19 : OffsetRow small1 small4 := ⟨(1,1),pairRow165,by left; decide +kernel⟩
def offset1_4_20 : OffsetRow small1 small4 := ⟨(1,2),pairRow173,by left; decide +kernel⟩
def offset1_4_21 : OffsetRow small1 small4 := ⟨(2,-2),pairRow353,by left; decide +kernel⟩
def offset1_4_22 : OffsetRow small1 small4 := ⟨(2,-1),pairRow304,by left; decide +kernel⟩
def offset1_4_23 : OffsetRow small1 small4 := ⟨(2,0),pairRow181,by left; decide +kernel⟩
def offset1_4_24 : OffsetRow small1 small4 := ⟨(2,1),pairRow188,by left; decide +kernel⟩
def offset1_4_25 : OffsetRow small1 small4 := ⟨(3,-1),pairRow312,by left; decide +kernel⟩
def offset1_4_26 : OffsetRow small1 small4 := ⟨(3,0),pairRow196,by left; decide +kernel⟩
def entries1_4 := [offset1_4_0,offset1_4_1,offset1_4_2,offset1_4_3,offset1_4_4,offset1_4_5,offset1_4_6,offset1_4_7,offset1_4_8,offset1_4_9,offset1_4_10,offset1_4_11,offset1_4_12,offset1_4_13,offset1_4_14,offset1_4_15,offset1_4_16,offset1_4_17,offset1_4_18,offset1_4_19,offset1_4_20,offset1_4_21,offset1_4_22,offset1_4_23,offset1_4_24,offset1_4_25,offset1_4_26]
def class1_4 : PairClass small1 small4 := ⟨entries1_4,by decide +kernel,by decide +kernel⟩
end HardinPairMargin
#print axioms HardinPairMargin.class1_4

import paircert.Templates
import paircert.Cert04
import paircert.Cert05
import paircert.Cert06
import paircert.Cert09
import paircert.Cert10
namespace HardinPairMargin
open HardinLattice HardinPairCodes
def offset1_1_0 : OffsetRow small1 small1 := ⟨(-3,0),pairRow197,by right; decide +kernel⟩
def offset1_1_1 : OffsetRow small1 small1 := ⟨(-2,-1),pairRow190,by right; decide +kernel⟩
def offset1_1_2 : OffsetRow small1 small1 := ⟨(-2,0),pairRow182,by right; decide +kernel⟩
def offset1_1_3 : OffsetRow small1 small1 := ⟨(-2,1),pairRow305,by right; decide +kernel⟩
def offset1_1_4 : OffsetRow small1 small1 := ⟨(-1,-2),pairRow175,by right; decide +kernel⟩
def offset1_1_5 : OffsetRow small1 small1 := ⟨(-1,-1),pairRow167,by right; decide +kernel⟩
def offset1_1_6 : OffsetRow small1 small1 := ⟨(-1,0),pairRow159,by right; decide +kernel⟩
def offset1_1_7 : OffsetRow small1 small1 := ⟨(-1,1),pairRow297,by right; decide +kernel⟩
def offset1_1_8 : OffsetRow small1 small1 := ⟨(-1,2),pairRow346,by right; decide +kernel⟩
def offset1_1_9 : OffsetRow small1 small1 := ⟨(0,-2),pairRow151,by right; decide +kernel⟩
def offset1_1_10 : OffsetRow small1 small1 := ⟨(0,-1),pairRow143,by right; decide +kernel⟩
def offset1_1_11 : OffsetRow small1 small1 := ⟨(0,0),pairRow135,by left; decide +kernel⟩
def offset1_1_12 : OffsetRow small1 small1 := ⟨(0,1),pairRow143,by left; decide +kernel⟩
def offset1_1_13 : OffsetRow small1 small1 := ⟨(0,2),pairRow151,by left; decide +kernel⟩
def offset1_1_14 : OffsetRow small1 small1 := ⟨(1,-2),pairRow346,by left; decide +kernel⟩
def offset1_1_15 : OffsetRow small1 small1 := ⟨(1,-1),pairRow297,by left; decide +kernel⟩
def offset1_1_16 : OffsetRow small1 small1 := ⟨(1,0),pairRow159,by left; decide +kernel⟩
def offset1_1_17 : OffsetRow small1 small1 := ⟨(1,1),pairRow167,by left; decide +kernel⟩
def offset1_1_18 : OffsetRow small1 small1 := ⟨(1,2),pairRow175,by left; decide +kernel⟩
def offset1_1_19 : OffsetRow small1 small1 := ⟨(2,-1),pairRow305,by left; decide +kernel⟩
def offset1_1_20 : OffsetRow small1 small1 := ⟨(2,0),pairRow182,by left; decide +kernel⟩
def offset1_1_21 : OffsetRow small1 small1 := ⟨(2,1),pairRow190,by left; decide +kernel⟩
def offset1_1_22 : OffsetRow small1 small1 := ⟨(3,0),pairRow197,by left; decide +kernel⟩
def entries1_1 := [offset1_1_0,offset1_1_1,offset1_1_2,offset1_1_3,offset1_1_4,offset1_1_5,offset1_1_6,offset1_1_7,offset1_1_8,offset1_1_9,offset1_1_10,offset1_1_11,offset1_1_12,offset1_1_13,offset1_1_14,offset1_1_15,offset1_1_16,offset1_1_17,offset1_1_18,offset1_1_19,offset1_1_20,offset1_1_21,offset1_1_22]
def class1_1 : PairClass small1 small1 := ⟨entries1_1,by decide +kernel,by decide +kernel⟩
end HardinPairMargin
#print axioms HardinPairMargin.class1_1

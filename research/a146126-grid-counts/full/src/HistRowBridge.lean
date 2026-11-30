import HistRows
import HistTreeData
namespace HardinSingle
open HardinShapeCert HardinLattice Finset
def checkListed (r : SignatureRow) : Bool := tree4.has r.shape (stamp r.shape)
def rs0 : List SignatureRow := [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23]
def hs0 : List ℕ := [3,513,7,515,1027,1537,262657,1538,15,519,1031,2055,27,4107,1539,262659,3075,525315,6147,1050627,786435,134479875,1572867,268959747]
theorem check0 : rs0.all checkListed = true := by decide +kernel
theorem hash0 : rs0.map (stamp ∘ SignatureRow.shape) = hs0 := by decide +kernel
def rs1 : List SignatureRow := [row24,row25,row26,row27,row28,row29,row30,row31,row32,row33,row34,row35,row36,row37,row38,row39,row40,row41,row42,row43,row44,row45,row46,row47]
def hs1 : List ℕ := [525,2565,3585,263681,525825,6657,1051137,786945,134480385,1573377,268960257,402653697,68853694977,1542,262662,786438,3586,263682,525826,787458,134480898,402654210,1548,3588]
theorem check1 : rs1.all checkListed = true := by decide +kernel
theorem hash1 : rs1.map (stamp ∘ SignatureRow.shape) = hs1 := by decide +kernel
def rs2 : List SignatureRow := [row48,row49,row50,row51,row52,row53,row54,row55,row56,row57,row58,row59,row60,row61,row62,row63,row64,row65,row66,row67,row68,row69,row70,row71]
def hs2 : List ℕ := [264708,788484,5640,31,527,1039,2063,4111,55,8215,1543,2567,262663,3079,525319,6151,1050631,12295,2101255,786439,134479879,1572871,268959751,3145735]
theorem check2 : rs2.all checkListed = true := by decide +kernel
theorem hash2 : rs2.map (stamp ∘ SignatureRow.shape) = hs2 := by decide +kernel
def rs3 : List SignatureRow := [row72,row73,row74,row75,row76,row77,row78,row79,row80,row81,row82,row83,row84,row85,row86,row87,row88,row89,row90,row91,row92,row93,row94,row95]
def hs3 : List ℕ := [537919495,59,539,1051,4123,8219,4619,5131,6155,12299,2101259,3587,263683,525827,6659,1051139,786947,134480387,1573379,268960259,402653699,68853694979,7171,527363]
theorem check3 : rs3.all checkListed = true := by decide +kernel
theorem hash3 : rs3.map (stamp ∘ SignatureRow.shape) = hs3 := by decide +kernel
def rs4 : List SignatureRow := [row96,row97,row98,row99,row100,row101,row102,row103,row104,row105,row106,row107,row108,row109,row110,row111,row112,row113,row114,row115,row116,row117,row118,row119]
def hs4 : List ℕ := [1051651,13315,2102275,787459,134480899,1573891,268960771,3146755,537920515,402654211,805307395,137707389955,14339,1054723,2103299,1574915,3147779,537921539,1835011,135004163,269221891,402915331,68853956611,3670019]
theorem check4 : rs4.all checkListed = true := by decide +kernel
theorem hash4 : rs4.map (stamp ∘ SignatureRow.shape) = hs4 := by decide +kernel
def rs5 : List SignatureRow := [row120,row121,row122,row123,row124,row125,row126,row127,row128,row129,row130,row131,row132,row133,row134,row135,row136,row137,row138,row139,row140,row141,row142,row143]
def hs5 : List ℕ := [270008323,538443779,403177475,805830659,137707913219,541,1549,2573,4621,262669,3589,6661,264709,1051141,5641,6665,7681,265729,527873,1052161,13825,2102785,787969,134481409]
theorem check5 : rs5.all checkListed = true := by decide +kernel
theorem hash5 : rs5.map (stamp ∘ SignatureRow.shape) = hs5 := by decide +kernel
def rs6 : List SignatureRow := [row144,row145,row146,row147,row148,row149,row150,row151,row152,row153,row154,row155,row156,row157,row158,row159,row160,row161,row162,row163,row164,row165,row166,row167]
def hs6 : List ℕ := [1574401,268961281,3147265,537921025,402654721,68853696001,805307905,137707390465,14849,268801,1055233,2103809,1313281,1575425,3148289,537922049,1835521,135004673,269222401,3408385,538182145,402915841,68853957121,805569025]
theorem check6 : rs6.all checkListed = true := by decide +kernel
theorem hash6 : rs6.map (stamp ∘ SignatureRow.shape) = hs6 := by decide +kernel
def rs7 : List SignatureRow := [row168,row169,row170,row171,row172,row173,row174,row175,row176,row177,row178,row179,row180,row181,row182,row183,row184,row185,row186,row187,row188,row189,row190,row191]
def hs7 : List ℕ := [137707651585,206158692865,35253091828225,3670529,270008833,538444289,403177985,805831169,137707913729,939524609,69122130433,137841607169,206292648449,35253225783809,1550,262670,786446,3590,263686,525830,264710,786950,134480390,787462]
theorem check7 : rs7.all checkListed = true := by decide +kernel
theorem hash7 : rs7.map (stamp ∘ SignatureRow.shape) = hs7 := by decide +kernel
def rs8 : List SignatureRow := [row192,row193,row194,row195,row196,row197,row198,row199,row200,row201,row202,row203,row204,row205,row206,row207,row208,row209,row210,row211,row212,row213,row214,row215]
def hs8 : List ℕ := [134480902,402654214,788486,1835014,135004166,269221894,403177478,1562,5642,7682,265730,527874,1052162,13826,2102786,787970,134481410,1574402,268961282,3147266,537921026,402654722,68853696002,805307906]
theorem check8 : rs8.all checkListed = true := by decide +kernel
theorem hash8 : rs8.map (stamp ∘ SignatureRow.shape) = hs8 := by decide +kernel
def rs9 : List SignatureRow := [row216,row217,row218,row219,row220,row221,row222,row223,row224,row225,row226,row227,row228,row229,row230,row231,row232,row233,row234,row235,row236,row237,row238,row239]
def hs9 : List ℕ := [137707390466,789506,134482946,402656258,1836034,135005186,269222914,402916354,68853957634,403178498,68854219778,206158955522,939525122,69122130946,137841607682,206426866690,1564,3596,5644,263692,525836,264716,787468,788492]
theorem check9 : rs9.all checkListed = true := by decide +kernel
theorem hash9 : rs9.map (stamp ∘ SignatureRow.shape) = hs9 := by decide +kernel
def rs10 : List SignatureRow := [row240,row241,row242,row243,row244,row245,row246,row247,row248,row249,row250,row251,row252,row253,row254,row255,row256,row257,row258,row259,row260,row261,row262,row263]
def hs10 : List ℕ := [1835020,7684,265732,527876,1052164,268804,788996,1313284,134482436,789508,134482948,402656260,792580,1837060,135006212,269223940,135530500,403179524,403703812,939526148,3608,5656,7688,13832]
theorem check10 : rs10.all checkListed = true := by decide +kernel
theorem hash10 : rs10.map (stamp ∘ SignatureRow.shape) = hs10 := by decide +kernel
def rs11 : List SignatureRow := [row264,row265,row266,row267,row268,row269,row270,row271,row272,row273]
def hs11 : List ℕ := [267784,529928,2102792,268808,791560,792584,1839112,2887688,11792,13840]
theorem check11 : rs11.all checkListed = true := by decide +kernel
theorem hash11 : rs11.map (stamp ∘ SignatureRow.shape) = hs11 := by decide +kernel
def batches : List (List SignatureRow) := [rs0,rs1,rs2,rs3,rs4,rs5,rs6,rs7,rs8,rs9,rs10,rs11]
def allHashes : List ℕ := [hs0,hs1,hs2,hs3,hs4,hs5,hs6,hs7,hs8,hs9,hs10,hs11].flatten
def rest1 : List SignatureRow := [row24,row25,row26,row27,row28,row29,row30,row31,row32,row33,row34,row35,row36,row37,row38,row39,row40,row41,row42,row43,row44,row45,row46,row47,row48,row49,row50,row51,row52,row53,row54,row55,row56,row57,row58,row59,row60,row61,row62,row63,row64,row65,row66,row67,row68,row69,row70,row71,row72,row73,row74,row75,row76,row77,row78,row79,row80,row81,row82,row83,row84,row85,row86,row87,row88,row89,row90,row91,row92,row93,row94,row95,row96,row97,row98,row99,row100,row101,row102,row103,row104,row105,row106,row107,row108,row109,row110,row111,row112,row113,row114,row115,row116,row117,row118,row119,row120,row121,row122,row123,row124,row125,row126,row127,row128,row129,row130,row131,row132,row133,row134,row135,row136,row137,row138,row139,row140,row141,row142,row143,row144,row145,row146,row147,row148,row149,row150,row151,row152,row153,row154,row155,row156,row157,row158,row159,row160,row161,row162,row163,row164,row165,row166,row167,row168,row169,row170,row171,row172,row173,row174,row175,row176,row177,row178,row179,row180,row181,row182,row183,row184,row185,row186,row187,row188,row189,row190,row191,row192,row193,row194,row195,row196,row197,row198,row199,row200,row201,row202,row203,row204,row205,row206,row207,row208,row209,row210,row211,row212,row213,row214,row215,row216,row217,row218,row219,row220,row221,row222,row223,row224,row225,row226,row227,row228,row229,row230,row231,row232,row233,row234,row235,row236,row237,row238,row239,row240,row241,row242,row243,row244,row245,row246,row247,row248,row249,row250,row251,row252,row253,row254,row255,row256,row257,row258,row259,row260,row261,row262,row263,row264,row265,row266,row267,row268,row269,row270,row271,row272,row273]
def rest2 : List SignatureRow := [row48,row49,row50,row51,row52,row53,row54,row55,row56,row57,row58,row59,row60,row61,row62,row63,row64,row65,row66,row67,row68,row69,row70,row71,row72,row73,row74,row75,row76,row77,row78,row79,row80,row81,row82,row83,row84,row85,row86,row87,row88,row89,row90,row91,row92,row93,row94,row95,row96,row97,row98,row99,row100,row101,row102,row103,row104,row105,row106,row107,row108,row109,row110,row111,row112,row113,row114,row115,row116,row117,row118,row119,row120,row121,row122,row123,row124,row125,row126,row127,row128,row129,row130,row131,row132,row133,row134,row135,row136,row137,row138,row139,row140,row141,row142,row143,row144,row145,row146,row147,row148,row149,row150,row151,row152,row153,row154,row155,row156,row157,row158,row159,row160,row161,row162,row163,row164,row165,row166,row167,row168,row169,row170,row171,row172,row173,row174,row175,row176,row177,row178,row179,row180,row181,row182,row183,row184,row185,row186,row187,row188,row189,row190,row191,row192,row193,row194,row195,row196,row197,row198,row199,row200,row201,row202,row203,row204,row205,row206,row207,row208,row209,row210,row211,row212,row213,row214,row215,row216,row217,row218,row219,row220,row221,row222,row223,row224,row225,row226,row227,row228,row229,row230,row231,row232,row233,row234,row235,row236,row237,row238,row239,row240,row241,row242,row243,row244,row245,row246,row247,row248,row249,row250,row251,row252,row253,row254,row255,row256,row257,row258,row259,row260,row261,row262,row263,row264,row265,row266,row267,row268,row269,row270,row271,row272,row273]
def rest3 : List SignatureRow := [row72,row73,row74,row75,row76,row77,row78,row79,row80,row81,row82,row83,row84,row85,row86,row87,row88,row89,row90,row91,row92,row93,row94,row95,row96,row97,row98,row99,row100,row101,row102,row103,row104,row105,row106,row107,row108,row109,row110,row111,row112,row113,row114,row115,row116,row117,row118,row119,row120,row121,row122,row123,row124,row125,row126,row127,row128,row129,row130,row131,row132,row133,row134,row135,row136,row137,row138,row139,row140,row141,row142,row143,row144,row145,row146,row147,row148,row149,row150,row151,row152,row153,row154,row155,row156,row157,row158,row159,row160,row161,row162,row163,row164,row165,row166,row167,row168,row169,row170,row171,row172,row173,row174,row175,row176,row177,row178,row179,row180,row181,row182,row183,row184,row185,row186,row187,row188,row189,row190,row191,row192,row193,row194,row195,row196,row197,row198,row199,row200,row201,row202,row203,row204,row205,row206,row207,row208,row209,row210,row211,row212,row213,row214,row215,row216,row217,row218,row219,row220,row221,row222,row223,row224,row225,row226,row227,row228,row229,row230,row231,row232,row233,row234,row235,row236,row237,row238,row239,row240,row241,row242,row243,row244,row245,row246,row247,row248,row249,row250,row251,row252,row253,row254,row255,row256,row257,row258,row259,row260,row261,row262,row263,row264,row265,row266,row267,row268,row269,row270,row271,row272,row273]
def rest4 : List SignatureRow := [row96,row97,row98,row99,row100,row101,row102,row103,row104,row105,row106,row107,row108,row109,row110,row111,row112,row113,row114,row115,row116,row117,row118,row119,row120,row121,row122,row123,row124,row125,row126,row127,row128,row129,row130,row131,row132,row133,row134,row135,row136,row137,row138,row139,row140,row141,row142,row143,row144,row145,row146,row147,row148,row149,row150,row151,row152,row153,row154,row155,row156,row157,row158,row159,row160,row161,row162,row163,row164,row165,row166,row167,row168,row169,row170,row171,row172,row173,row174,row175,row176,row177,row178,row179,row180,row181,row182,row183,row184,row185,row186,row187,row188,row189,row190,row191,row192,row193,row194,row195,row196,row197,row198,row199,row200,row201,row202,row203,row204,row205,row206,row207,row208,row209,row210,row211,row212,row213,row214,row215,row216,row217,row218,row219,row220,row221,row222,row223,row224,row225,row226,row227,row228,row229,row230,row231,row232,row233,row234,row235,row236,row237,row238,row239,row240,row241,row242,row243,row244,row245,row246,row247,row248,row249,row250,row251,row252,row253,row254,row255,row256,row257,row258,row259,row260,row261,row262,row263,row264,row265,row266,row267,row268,row269,row270,row271,row272,row273]
def rest5 : List SignatureRow := [row120,row121,row122,row123,row124,row125,row126,row127,row128,row129,row130,row131,row132,row133,row134,row135,row136,row137,row138,row139,row140,row141,row142,row143,row144,row145,row146,row147,row148,row149,row150,row151,row152,row153,row154,row155,row156,row157,row158,row159,row160,row161,row162,row163,row164,row165,row166,row167,row168,row169,row170,row171,row172,row173,row174,row175,row176,row177,row178,row179,row180,row181,row182,row183,row184,row185,row186,row187,row188,row189,row190,row191,row192,row193,row194,row195,row196,row197,row198,row199,row200,row201,row202,row203,row204,row205,row206,row207,row208,row209,row210,row211,row212,row213,row214,row215,row216,row217,row218,row219,row220,row221,row222,row223,row224,row225,row226,row227,row228,row229,row230,row231,row232,row233,row234,row235,row236,row237,row238,row239,row240,row241,row242,row243,row244,row245,row246,row247,row248,row249,row250,row251,row252,row253,row254,row255,row256,row257,row258,row259,row260,row261,row262,row263,row264,row265,row266,row267,row268,row269,row270,row271,row272,row273]
def rest6 : List SignatureRow := [row144,row145,row146,row147,row148,row149,row150,row151,row152,row153,row154,row155,row156,row157,row158,row159,row160,row161,row162,row163,row164,row165,row166,row167,row168,row169,row170,row171,row172,row173,row174,row175,row176,row177,row178,row179,row180,row181,row182,row183,row184,row185,row186,row187,row188,row189,row190,row191,row192,row193,row194,row195,row196,row197,row198,row199,row200,row201,row202,row203,row204,row205,row206,row207,row208,row209,row210,row211,row212,row213,row214,row215,row216,row217,row218,row219,row220,row221,row222,row223,row224,row225,row226,row227,row228,row229,row230,row231,row232,row233,row234,row235,row236,row237,row238,row239,row240,row241,row242,row243,row244,row245,row246,row247,row248,row249,row250,row251,row252,row253,row254,row255,row256,row257,row258,row259,row260,row261,row262,row263,row264,row265,row266,row267,row268,row269,row270,row271,row272,row273]
def rest7 : List SignatureRow := [row168,row169,row170,row171,row172,row173,row174,row175,row176,row177,row178,row179,row180,row181,row182,row183,row184,row185,row186,row187,row188,row189,row190,row191,row192,row193,row194,row195,row196,row197,row198,row199,row200,row201,row202,row203,row204,row205,row206,row207,row208,row209,row210,row211,row212,row213,row214,row215,row216,row217,row218,row219,row220,row221,row222,row223,row224,row225,row226,row227,row228,row229,row230,row231,row232,row233,row234,row235,row236,row237,row238,row239,row240,row241,row242,row243,row244,row245,row246,row247,row248,row249,row250,row251,row252,row253,row254,row255,row256,row257,row258,row259,row260,row261,row262,row263,row264,row265,row266,row267,row268,row269,row270,row271,row272,row273]
def rest8 : List SignatureRow := [row192,row193,row194,row195,row196,row197,row198,row199,row200,row201,row202,row203,row204,row205,row206,row207,row208,row209,row210,row211,row212,row213,row214,row215,row216,row217,row218,row219,row220,row221,row222,row223,row224,row225,row226,row227,row228,row229,row230,row231,row232,row233,row234,row235,row236,row237,row238,row239,row240,row241,row242,row243,row244,row245,row246,row247,row248,row249,row250,row251,row252,row253,row254,row255,row256,row257,row258,row259,row260,row261,row262,row263,row264,row265,row266,row267,row268,row269,row270,row271,row272,row273]
def rest9 : List SignatureRow := [row216,row217,row218,row219,row220,row221,row222,row223,row224,row225,row226,row227,row228,row229,row230,row231,row232,row233,row234,row235,row236,row237,row238,row239,row240,row241,row242,row243,row244,row245,row246,row247,row248,row249,row250,row251,row252,row253,row254,row255,row256,row257,row258,row259,row260,row261,row262,row263,row264,row265,row266,row267,row268,row269,row270,row271,row272,row273]
def rest10 : List SignatureRow := [row240,row241,row242,row243,row244,row245,row246,row247,row248,row249,row250,row251,row252,row253,row254,row255,row256,row257,row258,row259,row260,row261,row262,row263,row264,row265,row266,row267,row268,row269,row270,row271,row272,row273]
def rest11 : List SignatureRow := [row264,row265,row266,row267,row268,row269,row270,row271,row272,row273]
theorem link0 : rows = rs0 ++ rest1 := by rfl
theorem link1 : rest1 = rs1 ++ rest2 := by rfl
theorem link2 : rest2 = rs2 ++ rest3 := by rfl
theorem link3 : rest3 = rs3 ++ rest4 := by rfl
theorem link4 : rest4 = rs4 ++ rest5 := by rfl
theorem link5 : rest5 = rs5 ++ rest6 := by rfl
theorem link6 : rest6 = rs6 ++ rest7 := by rfl
theorem link7 : rest7 = rs7 ++ rest8 := by rfl
theorem link8 : rest8 = rs8 ++ rest9 := by rfl
theorem link9 : rest9 = rs9 ++ rest10 := by rfl
theorem link10 : rest10 = rs10 ++ rest11 := by rfl
theorem link11 : rest11 = rs11 := by rfl
theorem row_batches : rows=batches.flatten := by
  rw [link0,link1,link2,link3,link4,link5,link6,link7,link8,link9,link10,link11]
  simp only [batches,List.flatten_cons,List.flatten_nil,List.append_nil]
theorem rows_listed : rows.all checkListed=true := by
  rw [row_batches]
  simp only [batches,List.all_flatten,List.all_cons,List.all_nil,check0,check1,check2,check3,check4,check5,check6,check7,check8,check9,check10,check11,Bool.and_self]
theorem row_hashes : rows.map (stamp ∘ SignatureRow.shape)=allHashes := by
  rw [row_batches,List.map_flatten]
  simp only [batches,List.map_cons,List.map_nil,hash0,hash1,hash2,hash3,hash4,hash5,hash6,hash7,hash8,hash9,hash10,hash11]
  rfl
theorem hashes_nodup : allHashes.Nodup := by decide +kernel
theorem row_nodup : (rows.map SignatureRow.shape).Nodup := by
  apply List.Nodup.of_map stamp
  rw [List.map_map,row_hashes]
  exact hashes_nodup
theorem row_count : rows.length=274 := by decide +kernel
theorem tree_count : tree4.items.length=274 := by decide +kernel
theorem row_tree : (rows.map SignatureRow.shape).toFinset = tree4.items.toFinset := by
  apply Finset.eq_of_subset_of_card_le
  · intro s h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact List.mem_toFinset.mpr (Tree.sound (List.all_eq_true.mp rows_listed _ hr))
  · rw [List.toFinset_card_of_nodup row_nodup,List.length_map,row_count,←tree_count]
    exact List.toFinset_card_le _
end HardinSingle
#print axioms HardinSingle.row_tree

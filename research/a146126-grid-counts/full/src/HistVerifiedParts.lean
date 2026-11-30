import HistAtoms
import HistMerge
namespace HardinVerified
open HistAudit
def b0i0 : List ℕ := [99,120,129,175,270,274,404,420,479,679,699,704,720,845,925,949,950,1000]
theorem b0h0 : collect HardinSingle.event 0 b0i0=some (18,0,0) := by decide +kernel
def b0i1 : List ℕ := [1004,1025,1049,1050,1070,1249,1345,1374,1474,1495,1496,1497,1498,1499,1545,1579,1654,1895]
theorem b0h1 : collect HardinSingle.event 0 b0i1=some (24,1,0) := by decide +kernel
def b0i2 : List ℕ := [1924,1995,2000,2001,2002,2003,2004,2029,2079,2124,2145,2170,2171,2172,2173,2174,2179,2204]
theorem b0h2 : collect HardinSingle.event 0 b0i2=some (28,2,0) := by decide +kernel
def b0i3 : List ℕ := [2209,2214,2219,2224,2270,2279,2284,2289,2294,2299,2370,2379,2399,2404,2445,2475,2480,2485]
theorem b0h3 : collect HardinSingle.event 0 b0i3=some (35,3,0) := by decide +kernel
def b0i4 : List ℕ := [2490,2495,2500,2505,2510,2515,2520,2749,2779,2829,2899,2920,3024,3150,3151,3152,3153,3154]
theorem b0h4 : collect HardinSingle.event 0 b0i4=some (28,2,0) := by decide +kernel
def b0i5 : List ℕ := [3199,3250,3251,3252,3253,3254,3279,3470,3474,3554,3579,3620,3629,3704,3729,3779,3874,3945]
theorem b0h5 : collect HardinSingle.event 0 b0i5=some (24,1,0) := by decide +kernel
def b0i6 : List ℕ := [4049,4070,4195,4295,4324,4350,4355,4360,4365,4370,4474,4495,4550,4575,4625,4650,4675,4695]
theorem b0h6 : collect HardinSingle.event 0 b0i6=some (23,1,0) := by decide +kernel
def b0i7 : List ℕ := [4700,4725,4750,4874,4945,4975,5000,5025,5050,5054,5075,5079,5095,5099,5100,5104,5125,5150]
theorem b0h7 : collect HardinSingle.event 0 b0i7=some (18,0,0) := by decide +kernel
def b0i8 : List ℕ := [5175,5200,5225,5245,5250,5275,5300,5325,5350,5375,5400,5429,5449,5454,5479,5549,5570,5579]
theorem b0h8 : collect HardinSingle.event 0 b0i8=some (18,0,0) := by decide +kernel
def b0i9 : List ℕ := [5584,5589,5594,5599,5749,5770,5849,5870,5871,5872,5873,5874,5920,6029,6095,6099,6129,6174]
theorem b0h9 : collect HardinSingle.event 0 b0i9=some (28,2,0) := by decide +kernel
def b0i10 : List ℕ := [6249,6304,6395,6474,6549,6579,6645,6774]
theorem b0h10 : collect HardinSingle.event 0 b0i10=some (8,0,0) := by decide +kernel
def b0 : Bucket HardinSingle.event := ⟨⟨0,252,12,0⟩,b0i0++b0i1++b0i2++b0i3++b0i4++b0i5++b0i6++b0i7++b0i8++b0i9++b0i10,(collect_append b0i0 (b0i1++b0i2++b0i3++b0i4++b0i5++b0i6++b0i7++b0i8++b0i9++b0i10) b0h0 (collect_append b0i1 (b0i2++b0i3++b0i4++b0i5++b0i6++b0i7++b0i8++b0i9++b0i10) b0h1 (collect_append b0i2 (b0i3++b0i4++b0i5++b0i6++b0i7++b0i8++b0i9++b0i10) b0h2 (collect_append b0i3 (b0i4++b0i5++b0i6++b0i7++b0i8++b0i9++b0i10) b0h3 (collect_append b0i4 (b0i5++b0i6++b0i7++b0i8++b0i9++b0i10) b0h4 (collect_append b0i5 (b0i6++b0i7++b0i8++b0i9++b0i10) b0h5 (collect_append b0i6 (b0i7++b0i8++b0i9++b0i10) b0h6 (collect_append b0i7 (b0i8++b0i9++b0i10) b0h7 (collect_append b0i8 (b0i9++b0i10) b0h8 (collect_append b0i9 (b0i10) b0h9 b0h10))))))))))⟩
def b1 : Bucket HardinSingle.event := ⟨⟨19,1,0,0⟩,[0],by decide +kernel⟩
def b2 : Bucket HardinSingle.event := ⟨⟨291,1,0,0⟩,[1],by decide +kernel⟩
def b3 : Bucket HardinSingle.event := ⟨⟨292,1,0,0⟩,[50],by decide +kernel⟩
def b4 : Bucket HardinSingle.event := ⟨⟨529,1,0,0⟩,[4],by decide +kernel⟩
def b5 : Bucket HardinSingle.event := ⟨⟨546,1,0,0⟩,[3],by decide +kernel⟩
def b6 : Bucket HardinSingle.event := ⟨⟨547,8,1,0⟩,[2],by decide +kernel⟩
def b7 : Bucket HardinSingle.event := ⟨⟨564,1,0,0⟩,[51],by decide +kernel⟩
def b8 : Bucket HardinSingle.event := ⟨⟨565,2,0,0⟩,[200,300],by decide +kernel⟩
def b9 : Bucket HardinSingle.event := ⟨⟨802,1,0,0⟩,[54],by decide +kernel⟩
def b10 : Bucket HardinSingle.event := ⟨⟨819,1,0,0⟩,[53],by decide +kernel⟩
def b11 : Bucket HardinSingle.event := ⟨⟨820,7,1,0⟩,[52],by decide +kernel⟩
def b12 : Bucket HardinSingle.event := ⟨⟨837,2,0,0⟩,[201,301],by decide +kernel⟩
def b13 : Bucket HardinSingle.event := ⟨⟨838,3,0,0⟩,[1275,1400,1825],by decide +kernel⟩
def b14 : Bucket HardinSingle.event := ⟨⟨1075,2,0,0⟩,[204,304],by decide +kernel⟩
def b15 : Bucket HardinSingle.event := ⟨⟨1092,2,0,0⟩,[203,303],by decide +kernel⟩
def b16 : Bucket HardinSingle.event := ⟨⟨1093,11,2,0⟩,[202,302],by decide +kernel⟩
def b17 : Bucket HardinSingle.event := ⟨⟨1110,3,0,0⟩,[1276,1401,1826],by decide +kernel⟩
def b18 : Bucket HardinSingle.event := ⟨⟨1348,3,0,0⟩,[1279,1404,1829],by decide +kernel⟩
def b19 : Bucket HardinSingle.event := ⟨⟨1365,3,0,0⟩,[1278,1403,1828],by decide +kernel⟩
def b20 : Bucket HardinSingle.event := ⟨⟨1366,13,3,0⟩,[1277,1402,1827],by decide +kernel⟩
def b21 : Bucket HardinSingle.event := ⟨⟨4099,1,0,0⟩,[25],by decide +kernel⟩
def b22 : Bucket HardinSingle.event := ⟨⟨4116,1,0,0⟩,[75],by decide +kernel⟩
def b23 : Bucket HardinSingle.event := ⟨⟨4389,1,0,0⟩,[225],by decide +kernel⟩
def b24 : Bucket HardinSingle.event := ⟨⟨4645,1,0,0⟩,[600],by decide +kernel⟩
def b25 : Bucket HardinSingle.event := ⟨⟨4662,2,0,0⟩,[1300,1850],by decide +kernel⟩
def b26 : Bucket HardinSingle.event := ⟨⟨4918,1,0,0⟩,[3125],by decide +kernel⟩
def b27 : Bucket HardinSingle.event := ⟨⟨69667,1,0,0⟩,[26],by decide +kernel⟩
def b28 : Bucket HardinSingle.event := ⟨⟨69668,1,0,0⟩,[100],by decide +kernel⟩
def b29 : Bucket HardinSingle.event := ⟨⟨69940,1,0,0⟩,[76],by decide +kernel⟩
def b30 : Bucket HardinSingle.event := ⟨⟨69941,1,0,0⟩,[250],by decide +kernel⟩
def b31 : Bucket HardinSingle.event := ⟨⟨70213,2,0,0⟩,[226,601],by decide +kernel⟩
def b32 : Bucket HardinSingle.event := ⟨⟨70214,2,0,0⟩,[1325,1875],by decide +kernel⟩
def b33 : Bucket HardinSingle.event := ⟨⟨70486,3,0,0⟩,[1301,1851,3126],by decide +kernel⟩
def b34 : Bucket HardinSingle.event := ⟨⟨73747,1,0,0⟩,[5],by decide +kernel⟩
def b35 : Bucket HardinSingle.event := ⟨⟨73748,1,0,0⟩,[125],by decide +kernel⟩
def b36 : Bucket HardinSingle.event := ⟨⟨73765,1,0,0⟩,[350],by decide +kernel⟩
def b37 : Bucket HardinSingle.event := ⟨⟨74038,1,0,0⟩,[1450],by decide +kernel⟩
def b38 : Bucket HardinSingle.event := ⟨⟨74293,1,0,0⟩,[1150],by decide +kernel⟩
def b39 : Bucket HardinSingle.event := ⟨⟨74566,1,0,0⟩,[5800],by decide +kernel⟩
def b40 : Bucket HardinSingle.event := ⟨⟨1049089,1,0,0⟩,[29],by decide +kernel⟩
def b41 : Bucket HardinSingle.event := ⟨⟨1049361,1,0,0⟩,[104],by decide +kernel⟩
def b42 : Bucket HardinSingle.event := ⟨⟨1049634,1,0,0⟩,[279],by decide +kernel⟩
def b43 : Bucket HardinSingle.event := ⟨⟨1049635,1,0,0⟩,[329],by decide +kernel⟩
def b44 : Bucket HardinSingle.event := ⟨⟨1049907,2,0,0⟩,[1379,1929],by decide +kernel⟩
def b45 : Bucket HardinSingle.event := ⟨⟨1049908,1,0,0⟩,[1429],by decide +kernel⟩
def b46 : Bucket HardinSingle.event := ⟨⟨1114657,1,0,0⟩,[28],by decide +kernel⟩
def b47 : Bucket HardinSingle.event := ⟨⟨1114913,1,0,0⟩,[79],by decide +kernel⟩
def b48 : Bucket HardinSingle.event := ⟨⟨1114930,1,0,0⟩,[103],by decide +kernel⟩
def b49 : Bucket HardinSingle.event := ⟨⟨1115186,1,0,0⟩,[254],by decide +kernel⟩
def b50 : Bucket HardinSingle.event := ⟨⟨1115203,2,0,0⟩,[278,328],by decide +kernel⟩
def b51 : Bucket HardinSingle.event := ⟨⟨1115459,2,0,0⟩,[1354,1904],by decide +kernel⟩
def b52 : Bucket HardinSingle.event := ⟨⟨1115476,3,0,0⟩,[1378,1428,1928],by decide +kernel⟩
def b53 : Bucket HardinSingle.event := ⟨⟨1118755,9,1,0⟩,[27],by decide +kernel⟩
def b54 : Bucket HardinSingle.event := ⟨⟨1118772,1,0,0⟩,[101],by decide +kernel⟩
def b55 : Bucket HardinSingle.event := ⟨⟨1118773,2,0,0⟩,[275,325],by decide +kernel⟩
def b56 : Bucket HardinSingle.event := ⟨⟨1119027,1,0,0⟩,[78],by decide +kernel⟩
def b57 : Bucket HardinSingle.event := ⟨⟨1119028,16,2,0⟩,[77,102],by decide +kernel⟩
def b58 : Bucket HardinSingle.event := ⟨⟨1119045,3,0,0⟩,[251,276,326],by decide +kernel⟩
def b59 : Bucket HardinSingle.event := ⟨⟨1119046,5,0,0⟩,[1350,1375,1425,1900,1925],by decide +kernel⟩
def b60 : Bucket HardinSingle.event := ⟨⟨1119283,2,0,0⟩,[229,604],by decide +kernel⟩
def b61 : Bucket HardinSingle.event := ⟨⟨1119300,3,0,0⟩,[228,253,603],by decide +kernel⟩
def b62 : Bucket HardinSingle.event := ⟨⟨1119301,33,5,0⟩,[227,252,277,327,602],by decide +kernel⟩
def b63 : Bucket HardinSingle.event := ⟨⟨1119318,7,0,0⟩,[1326,1351,1376,1426,1876,1901,1926],by decide +kernel⟩
def b64 : Bucket HardinSingle.event := ⟨⟨1119556,5,0,0⟩,[1304,1329,1854,1879,3129],by decide +kernel⟩
def b65 : Bucket HardinSingle.event := ⟨⟨1119573,7,0,0⟩,[1303,1328,1353,1853,1878,1903,3128],by decide +kernel⟩
def b66 : Bucket HardinSingle.event := ⟨⟨1119574,54,10,0⟩,[1302,1327,1352,1377,1427,1852,1877,1902,1927,3127],by decide +kernel⟩
def b67 : Bucket HardinSingle.event := ⟨⟨1122853,1,0,0⟩,[625],by decide +kernel⟩
def b68 : Bucket HardinSingle.event := ⟨⟨1122870,2,0,0⟩,[1475,1950],by decide +kernel⟩
def b69 : Bucket HardinSingle.event := ⟨⟨1123126,2,0,0⟩,[3175,3200],by decide +kernel⟩
def b70 : Bucket HardinSingle.event := ⟨⟨1188131,1,0,0⟩,[6],by decide +kernel⟩
def b71 : Bucket HardinSingle.event := ⟨⟨1188148,1,0,0⟩,[126],by decide +kernel⟩
def b72 : Bucket HardinSingle.event := ⟨⟨1188149,1,0,0⟩,[400],by decide +kernel⟩
def b73 : Bucket HardinSingle.event := ⟨⟨1188404,1,0,0⟩,[176],by decide +kernel⟩
def b74 : Bucket HardinSingle.event := ⟨⟨1188421,2,0,0⟩,[351,626],by decide +kernel⟩
def b75 : Bucket HardinSingle.event := ⟨⟨1188422,2,0,0⟩,[1525,1975],by decide +kernel⟩
def b76 : Bucket HardinSingle.event := ⟨⟨1188677,2,0,0⟩,[926,1151],by decide +kernel⟩
def b77 : Bucket HardinSingle.event := ⟨⟨1188694,5,0,0⟩,[1451,1476,1951,3176,3201],by decide +kernel⟩
def b78 : Bucket HardinSingle.event := ⟨⟨1188950,3,0,0⟩,[4551,4976,5801],by decide +kernel⟩
def b79 : Bucket HardinSingle.event := ⟨⟨1192228,1,0,0⟩,[55],by decide +kernel⟩
def b80 : Bucket HardinSingle.event := ⟨⟨1192229,1,0,0⟩,[650],by decide +kernel⟩
def b81 : Bucket HardinSingle.event := ⟨⟨1192246,1,0,0⟩,[2075],by decide +kernel⟩
def b82 : Bucket HardinSingle.event := ⟨⟨1192501,2,0,0⟩,[1175,1250],by decide +kernel⟩
def b83 : Bucket HardinSingle.event := ⟨⟨1192502,1,0,0⟩,[3350],by decide +kernel⟩
def b84 : Bucket HardinSingle.event := ⟨⟨1192774,4,0,0⟩,[5825,5850,6500,6525],by decide +kernel⟩
def b85 : Bucket HardinSingle.event := ⟨⟨2163217,1,0,0⟩,[9],by decide +kernel⟩
def b86 : Bucket HardinSingle.event := ⟨⟨2163473,1,0,0⟩,[179],by decide +kernel⟩
def b87 : Bucket HardinSingle.event := ⟨⟨2163745,1,0,0⟩,[354],by decide +kernel⟩
def b88 : Bucket HardinSingle.event := ⟨⟨2163763,1,0,0⟩,[454],by decide +kernel⟩
def b89 : Bucket HardinSingle.event := ⟨⟨2164018,1,0,0⟩,[1529],by decide +kernel⟩
def b90 : Bucket HardinSingle.event := ⟨⟨2164036,1,0,0⟩,[1629],by decide +kernel⟩
def b91 : Bucket HardinSingle.event := ⟨⟨2167843,1,0,0⟩,[629],by decide +kernel⟩
def b92 : Bucket HardinSingle.event := ⟨⟨2168115,2,0,0⟩,[1479,3204],by decide +kernel⟩
def b93 : Bucket HardinSingle.event := ⟨⟨2168116,2,0,0⟩,[1954,1979],by decide +kernel⟩
def b94 : Bucket HardinSingle.event := ⟨⟨2232866,1,0,0⟩,[8],by decide +kernel⟩
def b95 : Bucket HardinSingle.event := ⟨⟨2233138,1,0,0⟩,[178],by decide +kernel⟩
def b96 : Bucket HardinSingle.event := ⟨⟨2233139,1,0,0⟩,[128],by decide +kernel⟩
def b97 : Bucket HardinSingle.event := ⟨⟨2233394,1,0,0⟩,[929],by decide +kernel⟩
def b98 : Bucket HardinSingle.event := ⟨⟨2233411,2,0,0⟩,[353,628],by decide +kernel⟩
def b99 : Bucket HardinSingle.event := ⟨⟨2233412,2,0,0⟩,[403,453],by decide +kernel⟩
def g0 : List (Bucket HardinSingle.event) := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,b54,b55,b56,b57,b58,b59,b60,b61,b62,b63,b64,b65,b66,b67,b68,b69,b70,b71,b72,b73,b74,b75,b76,b77,b78,b79,b80,b81,b82,b83,b84,b85,b86,b87,b88,b89,b90,b91,b92,b93,b94,b95,b96,b97,b98,b99]
theorem hm0 : HardinMask.cover (g0.flatMap Bucket.ids) = 0x4000000000000000000000000000000020000000000000000800000020000020000010000004000000000000000000080000000000000000000001000000000000020000000000000000004000000000020000000880000000000000002000000000000000000000000001000000000007c00006000002000003000000040000200000000000000000000000000000000000008421080400002000000000000000008000004200002000000100000080000040000020000010000008000004200002000001000000800000400000200001188000880000440000020000010000018000000200000000000000000400000000000000000000000000000040000020000010800008000004000002000000000000800000c000000000000080000400000000000000000000000004210840000010000000800000000000000000000000080000000000000000000000000000004000020000000000000000000000000200000000000000000400000000000000000000000800000000000200000100000000000000000020100000000008000004000000000000000000044000000000000000000000000000004000000000000000008000007c000000000013800001800007c00003e0000000000000000000000001000000000000000000000000010000080000000000000000200000000000080000002000000000000000000000000000000000000000000000000000000001084210842108000000200000000010800008040000000000000000084210804000000000010842100000087c00000200001000000000008800000000002000001f080008800004c00003f00001f08000f800007c00003e000000000000000000000000000000000000000000400000200000000000080000000200022000000f80009c00000c00003e00001f00000fc00007c20003e00001f00000f8000006000000000000000000800000c0000000000000000000400006000002000011000000000000600002600000000000000000002000000000000000000000000000000100010800008000000400003600001f00000000000000000000000000000080000060000000100019000000000006c00003e00001f00000fc40007c00003e00001f00000d800000000003610001f80000f80000fc00003e00037f := by decide +kernel
theorem hl0 : (g0.flatMap Bucket.ids).length = 371 := by decide +kernel
end HardinVerified
namespace HardinVerified
open HistAudit
def b100 : Bucket HardinSingle.event := ⟨⟨2233667,2,0,0⟩,[1454,3179],by decide +kernel⟩
def b101 : Bucket HardinSingle.event := ⟨⟨2233684,5,0,0⟩,[1478,1528,1953,1978,3203],by decide +kernel⟩
def b102 : Bucket HardinSingle.event := ⟨⟨2233685,3,0,0⟩,[1578,1628,2028],by decide +kernel⟩
def b103 : Bucket HardinSingle.event := ⟨⟨2236963,8,1,0⟩,[7],by decide +kernel⟩
def b104 : Bucket HardinSingle.event := ⟨⟨2236981,1,0,0⟩,[450],by decide +kernel⟩
def b105 : Bucket HardinSingle.event := ⟨⟨2237236,16,2,0⟩,[127,177],by decide +kernel⟩
def b106 : Bucket HardinSingle.event := ⟨⟨2237253,2,0,0⟩,[401,451],by decide +kernel⟩
def b107 : Bucket HardinSingle.event := ⟨⟨2237254,3,0,0⟩,[1575,1625,2025],by decide +kernel⟩
def b108 : Bucket HardinSingle.event := ⟨⟨2237491,1,0,0⟩,[1154],by decide +kernel⟩
def b109 : Bucket HardinSingle.event := ⟨⟨2237508,2,0,0⟩,[928,1153],by decide +kernel⟩
def b110 : Bucket HardinSingle.event := ⟨⟨2237509,41,6,0⟩,[352,402,452,627,927,1152],by decide +kernel⟩
def b111 : Bucket HardinSingle.event := ⟨⟨2237526,5,0,0⟩,[1526,1576,1626,1976,2026],by decide +kernel⟩
def b112 : Bucket HardinSingle.event := ⟨⟨2237764,3,0,0⟩,[4554,4979,5804],by decide +kernel⟩
def b113 : Bucket HardinSingle.event := ⟨⟨2237781,5,0,0⟩,[1453,3178,4553,4978,5803],by decide +kernel⟩
def b114 : Bucket HardinSingle.event := ⟨⟨2237782,77,13,0⟩,[1452,1477,1527,1577,1627,1952,1977,2027,3177,3202,4552,4977,5802],by decide +kernel⟩
def b115 : Bucket HardinSingle.event := ⟨⟨2241061,1,0,0⟩,[725],by decide +kernel⟩
def b116 : Bucket HardinSingle.event := ⟨⟨2241078,1,0,0⟩,[2150],by decide +kernel⟩
def b117 : Bucket HardinSingle.event := ⟨⟨2241334,2,0,0⟩,[3275,3375],by decide +kernel⟩
def b118 : Bucket HardinSingle.event := ⟨⟨2306612,1,0,0⟩,[56],by decide +kernel⟩
def b119 : Bucket HardinSingle.event := ⟨⟨2306629,2,0,0⟩,[651,726],by decide +kernel⟩
def b120 : Bucket HardinSingle.event := ⟨⟨2306630,2,0,0⟩,[2350,2425],by decide +kernel⟩
def b121 : Bucket HardinSingle.event := ⟨⟨2306885,3,0,0⟩,[1001,1176,1251],by decide +kernel⟩
def b122 : Bucket HardinSingle.event := ⟨⟨2306902,5,0,0⟩,[2076,2151,3276,3351,3376],by decide +kernel⟩
def b123 : Bucket HardinSingle.event := ⟨⟨2307158,6,0,0⟩,[4626,5001,5826,5851,6501,6526],by decide +kernel⟩
def b124 : Bucket HardinSingle.event := ⟨⟨2310709,2,0,0⟩,[205,305],by decide +kernel⟩
def b125 : Bucket HardinSingle.event := ⟨⟨2310710,2,0,0⟩,[3400,3500],by decide +kernel⟩
def b126 : Bucket HardinSingle.event := ⟨⟨2310982,5,0,0⟩,[6025,6550,6575,6800,6825],by decide +kernel⟩
def b127 : Bucket HardinSingle.event := ⟨⟨3281698,1,0,0⟩,[59],by decide +kernel⟩
def b128 : Bucket HardinSingle.event := ⟨⟨3281954,1,0,0⟩,[1179],by decide +kernel⟩
def b129 : Bucket HardinSingle.event := ⟨⟨3281971,2,0,0⟩,[654,729],by decide +kernel⟩
def b130 : Bucket HardinSingle.event := ⟨⟨3282226,1,0,0⟩,[4629],by decide +kernel⟩
def b131 : Bucket HardinSingle.event := ⟨⟨3282227,1,0,0⟩,[3379],by decide +kernel⟩
def b132 : Bucket HardinSingle.event := ⟨⟨3282244,4,0,0⟩,[2154,2354,2429,2704],by decide +kernel⟩
def b133 : Bucket HardinSingle.event := ⟨⟨3286051,1,0,0⟩,[1254],by decide +kernel⟩
def b134 : Bucket HardinSingle.event := ⟨⟨3286323,1,0,0⟩,[5854],by decide +kernel⟩
def b135 : Bucket HardinSingle.event := ⟨⟨3286324,2,0,0⟩,[3354,5004],by decide +kernel⟩
def b136 : Bucket HardinSingle.event := ⟨⟨3351347,1,0,0⟩,[58],by decide +kernel⟩
def b137 : Bucket HardinSingle.event := ⟨⟨3351619,2,0,0⟩,[1178,1253],by decide +kernel⟩
def b138 : Bucket HardinSingle.event := ⟨⟨3351620,3,0,0⟩,[653,728,1003],by decide +kernel⟩
def b139 : Bucket HardinSingle.event := ⟨⟨3351875,2,0,0⟩,[5829,6529],by decide +kernel⟩
def b140 : Bucket HardinSingle.event := ⟨⟨3351892,5,0,0⟩,[3353,3378,4628,5003,5853],by decide +kernel⟩
def b141 : Bucket HardinSingle.event := ⟨⟨3351893,6,0,0⟩,[2078,2153,2353,2428,2703,3278],by decide +kernel⟩
def b142 : Bucket HardinSingle.event := ⟨⟨3355444,7,1,0⟩,[57],by decide +kernel⟩
def b143 : Bucket HardinSingle.event := ⟨⟨3355462,1,0,0⟩,[2700],by decide +kernel⟩
def b144 : Bucket HardinSingle.event := ⟨⟨3355717,33,5,0⟩,[652,727,1002,1177,1252],by decide +kernel⟩
def b145 : Bucket HardinSingle.event := ⟨⟨3355734,3,0,0⟩,[2351,2426,2701],by decide +kernel⟩
def b146 : Bucket HardinSingle.event := ⟨⟨3355972,1,0,0⟩,[6504],by decide +kernel⟩
def b147 : Bucket HardinSingle.event := ⟨⟨3355989,3,0,0⟩,[5828,6503,6528],by decide +kernel⟩
def b148 : Bucket HardinSingle.event := ⟨⟨3355990,82,14,0⟩,[2077,2152,2352,2427,2702,3277,3352,3377,4627,5002,5827,5852,6502,6527],by decide +kernel⟩
def b149 : Bucket HardinSingle.event := ⟨⟨3359542,1,0,0⟩,[3800],by decide +kernel⟩
def b150 : Bucket HardinSingle.event := ⟨⟨3425093,2,0,0⟩,[206,306],by decide +kernel⟩
def b151 : Bucket HardinSingle.event := ⟨⟨3425110,3,0,0⟩,[3401,3501,3801],by decide +kernel⟩
def b152 : Bucket HardinSingle.event := ⟨⟨3425366,7,0,0⟩,[5026,5126,6026,6551,6576,6801,6826],by decide +kernel⟩
def b153 : Bucket HardinSingle.event := ⟨⟨3429190,3,0,0⟩,[1280,1405,1830],by decide +kernel⟩
def b154 : Bucket HardinSingle.event := ⟨⟨4400179,2,0,0⟩,[209,309],by decide +kernel⟩
def b155 : Bucket HardinSingle.event := ⟨⟨4400435,2,0,0⟩,[6554,6829],by decide +kernel⟩
def b156 : Bucket HardinSingle.event := ⟨⟨4400452,5,0,0⟩,[3404,3504,3804,5029,5129],by decide +kernel⟩
def b157 : Bucket HardinSingle.event := ⟨⟨4404532,1,0,0⟩,[6804],by decide +kernel⟩
def b158 : Bucket HardinSingle.event := ⟨⟨4469828,2,0,0⟩,[208,308],by decide +kernel⟩
def b159 : Bucket HardinSingle.event := ⟨⟨4470100,3,0,0⟩,[6553,6803,6828],by decide +kernel⟩
def b160 : Bucket HardinSingle.event := ⟨⟨4470101,7,0,0⟩,[3403,3503,3803,5028,5128,6028,6578],by decide +kernel⟩
def b161 : Bucket HardinSingle.event := ⟨⟨4473925,11,2,0⟩,[207,307],by decide +kernel⟩
def b162 : Bucket HardinSingle.event := ⟨⟨4474198,54,10,0⟩,[3402,3502,3802,5027,5127,6027,6552,6577,6802,6827],by decide +kernel⟩
def b163 : Bucket HardinSingle.event := ⟨⟨4543574,3,0,0⟩,[1281,1406,1831],by decide +kernel⟩
def b164 : Bucket HardinSingle.event := ⟨⟨5518660,3,0,0⟩,[1284,1409,1834],by decide +kernel⟩
def b165 : Bucket HardinSingle.event := ⟨⟨5588309,3,0,0⟩,[1283,1408,1833],by decide +kernel⟩
def b166 : Bucket HardinSingle.event := ⟨⟨5592406,13,3,0⟩,[1282,1407,1832],by decide +kernel⟩
def b167 : Bucket HardinSingle.event := ⟨⟨16785411,1,0,0⟩,[30],by decide +kernel⟩
def b168 : Bucket HardinSingle.event := ⟨⟨16785412,1,0,0⟩,[150],by decide +kernel⟩
def b169 : Bucket HardinSingle.event := ⟨⟨16785429,1,0,0⟩,[375],by decide +kernel⟩
def b170 : Bucket HardinSingle.event := ⟨⟨16785702,1,0,0⟩,[1500],by decide +kernel⟩
def b171 : Bucket HardinSingle.event := ⟨⟨16785958,1,0,0⟩,[3225],by decide +kernel⟩
def b172 : Bucket HardinSingle.event := ⟨⟨16855060,1,0,0⟩,[80],by decide +kernel⟩
def b173 : Bucket HardinSingle.event := ⟨⟨16855061,1,0,0⟩,[675],by decide +kernel⟩
def b174 : Bucket HardinSingle.event := ⟨⟨16855078,1,0,0⟩,[2100],by decide +kernel⟩
def b175 : Bucket HardinSingle.event := ⟨⟨16855606,1,0,0⟩,[5875],by decide +kernel⟩
def b176 : Bucket HardinSingle.event := ⟨⟨17904165,1,0,0⟩,[1200],by decide +kernel⟩
def b177 : Bucket HardinSingle.event := ⟨⟨17904166,1,0,0⟩,[3300],by decide +kernel⟩
def b178 : Bucket HardinSingle.event := ⟨⟨17904438,1,0,0⟩,[5925],by decide +kernel⟩
def b179 : Bucket HardinSingle.event := ⟨⟨17973541,1,0,0⟩,[230],by decide +kernel⟩
def b180 : Bucket HardinSingle.event := ⟨⟨17973542,1,0,0⟩,[3425],by decide +kernel⟩
def b181 : Bucket HardinSingle.event := ⟨⟨17973814,2,0,0⟩,[6050,6600],by decide +kernel⟩
def b182 : Bucket HardinSingle.event := ⟨⟨19022373,1,0,0⟩,[605],by decide +kernel⟩
def b183 : Bucket HardinSingle.event := ⟨⟨19022374,1,0,0⟩,[3825],by decide +kernel⟩
def b184 : Bucket HardinSingle.event := ⟨⟨19022646,2,0,0⟩,[6125,6675],by decide +kernel⟩
def b185 : Bucket HardinSingle.event := ⟨⟨19092022,2,0,0⟩,[1305,1855],by decide +kernel⟩
def b186 : Bucket HardinSingle.event := ⟨⟨20140854,1,0,0⟩,[3130],by decide +kernel⟩
def b187 : Bucket HardinSingle.event := ⟨⟨33558529,1,0,0⟩,[45],by decide +kernel⟩
def b188 : Bucket HardinSingle.event := ⟨⟨33562626,1,0,0⟩,[40],by decide +kernel⟩
def b189 : Bucket HardinSingle.event := ⟨⟨33562627,8,1,0⟩,[35],by decide +kernel⟩
def b190 : Bucket HardinSingle.event := ⟨⟨33562645,1,0,0⟩,[525],by decide +kernel⟩
def b191 : Bucket HardinSingle.event := ⟨⟨33562918,1,0,0⟩,[1700],by decide +kernel⟩
def b192 : Bucket HardinSingle.event := ⟨⟨33566724,1,0,0⟩,[155],by decide +kernel⟩
def b193 : Bucket HardinSingle.event := ⟨⟨33566725,2,0,0⟩,[800,900],by decide +kernel⟩
def b194 : Bucket HardinSingle.event := ⟨⟨33566742,2,0,0⟩,[2225,2325],by decide +kernel⟩
def b195 : Bucket HardinSingle.event := ⟨⟨33632293,1,0,0⟩,[1100],by decide +kernel⟩
def b196 : Bucket HardinSingle.event := ⟨⟨33632566,1,0,0⟩,[4800],by decide +kernel⟩
def b197 : Bucket HardinSingle.event := ⟨⟨33636373,2,0,0⟩,[380,530],by decide +kernel⟩
def b198 : Bucket HardinSingle.event := ⟨⟨33636374,2,0,0⟩,[3575,3725],by decide +kernel⟩
def b199 : Bucket HardinSingle.event := ⟨⟨34685478,1,0,0⟩,[6200],by decide +kernel⟩
def g1 : List (Bucket HardinSingle.event) := [b100,b101,b102,b103,b104,b105,b106,b107,b108,b109,b110,b111,b112,b113,b114,b115,b116,b117,b118,b119,b120,b121,b122,b123,b124,b125,b126,b127,b128,b129,b130,b131,b132,b133,b134,b135,b136,b137,b138,b139,b140,b141,b142,b143,b144,b145,b146,b147,b148,b149,b150,b151,b152,b153,b154,b155,b156,b157,b158,b159,b160,b161,b162,b163,b164,b165,b166,b167,b168,b169,b170,b171,b172,b173,b174,b175,b176,b177,b178,b179,b180,b181,b182,b183,b184,b185,b186,b187,b188,b189,b190,b191,b192,b193,b194,b195,b196,b197,b198,b199]
theorem hm1 : HardinMask.cover (g1.flatMap Bucket.ids) = 0x3e00001f00000000000000000000000000000008000000000000000001000007800007c00003c00001e0000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000002000000000000000000400001e0000000000000000000000002000000000000800007800003c00001c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c000000000000000000000003c00001e00000e000000000000000000000000000000000000000000010000000000000000000000000000000000000000003c0000000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200001f00000000000000000020000000000000000000000000000000000000800000000000000001f000000000000000000200001f00000f8000078000000000001000007800000000000200000c00000e0000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f00000000000000000000000000000000000000000000000000000000000000000003e000000000000000007c0000020000000000000000000000002000000000000000007c000000000001000007000000000001e000000000007000003000000000000000000000000800007c00000000000000000000000000000001000000000000000001e000000000007800000000001c00000100000600000700000000003e000000000000000000000000200001f0000007800000000000100000f0000070000000000001000000000000000000000000e00000000000000000180000010000000000000000000000001000000000000000003e00000000000080000780000080000200000000000000000042000000000000000001c00000000000600001080000100000000003e000000000000000000400003e000000200000840000080000000000100000f00210840000080 := by decide +kernel
theorem hl1 : (g1.flatMap Bucket.ids).length = 249 := by decide +kernel
end HardinVerified
namespace HardinVerified
open HistAudit
def b200 : Bucket HardinSingle.event := ⟨⟨34750757,1,0,0⟩,[955],by decide +kernel⟩
def b201 : Bucket HardinSingle.event := ⟨⟨34750774,1,0,0⟩,[5450],by decide +kernel⟩
def b202 : Bucket HardinSingle.event := ⟨⟨34751030,1,0,0⟩,[6250],by decide +kernel⟩
def b203 : Bucket HardinSingle.event := ⟨⟨34754854,2,0,0⟩,[1505,1705],by decide +kernel⟩
def b204 : Bucket HardinSingle.event := ⟨⟨35803686,1,0,0⟩,[3230],by decide +kernel⟩
def b205 : Bucket HardinSingle.event := ⟨⟨35869238,1,0,0⟩,[4580],by decide +kernel⟩
def b206 : Bucket HardinSingle.event := ⟨⟨50339842,1,0,0⟩,[170],by decide +kernel⟩
def b207 : Bucket HardinSingle.event := ⟨⟨50343939,1,0,0⟩,[165],by decide +kernel⟩
def b208 : Bucket HardinSingle.event := ⟨⟨50343940,7,1,0⟩,[160],by decide +kernel⟩
def b209 : Bucket HardinSingle.event := ⟨⟨50343958,1,0,0⟩,[2950],by decide +kernel⟩
def b210 : Bucket HardinSingle.event := ⟨⟨50348037,2,0,0⟩,[805,905],by decide +kernel⟩
def b211 : Bucket HardinSingle.event := ⟨⟨50348038,3,0,0⟩,[4150,4250,4525],by decide +kernel⟩
def b212 : Bucket HardinSingle.event := ⟨⟨50413606,1,0,0⟩,[5600],by decide +kernel⟩
def b213 : Bucket HardinSingle.event := ⟨⟨50417686,3,0,0⟩,[2230,2330,2955],by decide +kernel⟩
def b214 : Bucket HardinSingle.event := ⟨⟨51532070,1,0,0⟩,[4755],by decide +kernel⟩
def b215 : Bucket HardinSingle.event := ⟨⟨67121155,2,0,0⟩,[820,920],by decide +kernel⟩
def b216 : Bucket HardinSingle.event := ⟨⟨67125252,2,0,0⟩,[815,915],by decide +kernel⟩
def b217 : Bucket HardinSingle.event := ⟨⟨67125253,11,2,0⟩,[810,910],by decide +kernel⟩
def b218 : Bucket HardinSingle.event := ⟨⟨67129350,3,0,0⟩,[4155,4255,4530],by decide +kernel⟩
def b219 : Bucket HardinSingle.event := ⟨⟨83902468,3,0,0⟩,[4170,4270,4545],by decide +kernel⟩
def b220 : Bucket HardinSingle.event := ⟨⟨83906565,3,0,0⟩,[4165,4265,4540],by decide +kernel⟩
def b221 : Bucket HardinSingle.event := ⟨⟨83906566,13,3,0⟩,[4160,4260,4535],by decide +kernel⟩
def b222 : Bucket HardinSingle.event := ⟨⟨285351971,1,0,0⟩,[31],by decide +kernel⟩
def b223 : Bucket HardinSingle.event := ⟨⟨285351988,1,0,0⟩,[151],by decide +kernel⟩
def b224 : Bucket HardinSingle.event := ⟨⟨285351989,1,0,0⟩,[425],by decide +kernel⟩
def b225 : Bucket HardinSingle.event := ⟨⟨285352261,1,0,0⟩,[376],by decide +kernel⟩
def b226 : Bucket HardinSingle.event := ⟨⟨285352262,1,0,0⟩,[1550],by decide +kernel⟩
def b227 : Bucket HardinSingle.event := ⟨⟨285352517,1,0,0⟩,[951],by decide +kernel⟩
def b228 : Bucket HardinSingle.event := ⟨⟨285352534,2,0,0⟩,[1501,3226],by decide +kernel⟩
def b229 : Bucket HardinSingle.event := ⟨⟨285352790,1,0,0⟩,[4576],by decide +kernel⟩
def b230 : Bucket HardinSingle.event := ⟨⟨285356068,1,0,0⟩,[105],by decide +kernel⟩
def b231 : Bucket HardinSingle.event := ⟨⟨285356069,1,0,0⟩,[700],by decide +kernel⟩
def b232 : Bucket HardinSingle.event := ⟨⟨285356086,1,0,0⟩,[2125],by decide +kernel⟩
def b233 : Bucket HardinSingle.event := ⟨⟨285356614,1,0,0⟩,[5900],by decide +kernel⟩
def b234 : Bucket HardinSingle.event := ⟨⟨286470452,1,0,0⟩,[81],by decide +kernel⟩
def b235 : Bucket HardinSingle.event := ⟨⟨286470469,1,0,0⟩,[676],by decide +kernel⟩
def b236 : Bucket HardinSingle.event := ⟨⟨286470470,1,0,0⟩,[2375],by decide +kernel⟩
def b237 : Bucket HardinSingle.event := ⟨⟨286470725,2,0,0⟩,[1026,1201],by decide +kernel⟩
def b238 : Bucket HardinSingle.event := ⟨⟨286470742,2,0,0⟩,[2101,3301],by decide +kernel⟩
def b239 : Bucket HardinSingle.event := ⟨⟨286470998,4,0,0⟩,[4651,4701,5876,5926],by decide +kernel⟩
def b240 : Bucket HardinSingle.event := ⟨⟨286474549,1,0,0⟩,[255],by decide +kernel⟩
def b241 : Bucket HardinSingle.event := ⟨⟨286474550,1,0,0⟩,[3450],by decide +kernel⟩
def b242 : Bucket HardinSingle.event := ⟨⟨286474822,2,0,0⟩,[6075,6625],by decide +kernel⟩
def b243 : Bucket HardinSingle.event := ⟨⟨287588933,2,0,0⟩,[231,606],by decide +kernel⟩
def b244 : Bucket HardinSingle.event := ⟨⟨287588950,2,0,0⟩,[3426,3826],by decide +kernel⟩
def b245 : Bucket HardinSingle.event := ⟨⟨287589206,5,0,0⟩,[5051,6051,6126,6601,6676],by decide +kernel⟩
def b246 : Bucket HardinSingle.event := ⟨⟨287593030,2,0,0⟩,[1330,1880],by decide +kernel⟩
def b247 : Bucket HardinSingle.event := ⟨⟨288707414,3,0,0⟩,[1306,1856,3131],by decide +kernel⟩
def b248 : Bucket HardinSingle.event := ⟨⟨301989889,1,0,0⟩,[20],by decide +kernel⟩
def b249 : Bucket HardinSingle.event := ⟨⟨302063617,1,0,0⟩,[15],by decide +kernel⟩
def b250 : Bucket HardinSingle.event := ⟨⟨302063635,9,1,0⟩,[10],by decide +kernel⟩
def b251 : Bucket HardinSingle.event := ⟨⟨302063653,1,0,0⟩,[500],by decide +kernel⟩
def b252 : Bucket HardinSingle.event := ⟨⟨302063925,1,0,0⟩,[975],by decide +kernel⟩
def b253 : Bucket HardinSingle.event := ⟨⟨302063926,1,0,0⟩,[1675],by decide +kernel⟩
def b254 : Bucket HardinSingle.event := ⟨⟨302064198,1,0,0⟩,[4600],by decide +kernel⟩
def b255 : Bucket HardinSingle.event := ⟨⟨302067732,1,0,0⟩,[130],by decide +kernel⟩
def b256 : Bucket HardinSingle.event := ⟨⟨302067733,2,0,0⟩,[775,875],by decide +kernel⟩
def b257 : Bucket HardinSingle.event := ⟨⟨302067750,2,0,0⟩,[2200,2300],by decide +kernel⟩
def b258 : Bucket HardinSingle.event := ⟨⟨302133284,1,0,0⟩,[180],by decide +kernel⟩
def b259 : Bucket HardinSingle.event := ⟨⟨302133301,2,0,0⟩,[1075,1125],by decide +kernel⟩
def b260 : Bucket HardinSingle.event := ⟨⟨302133302,1,0,0⟩,[2625],by decide +kernel⟩
def b261 : Bucket HardinSingle.event := ⟨⟨302133574,2,0,0⟩,[4775,4825],by decide +kernel⟩
def b262 : Bucket HardinSingle.event := ⟨⟨302133830,1,0,0⟩,[5950],by decide +kernel⟩
def b263 : Bucket HardinSingle.event := ⟨⟨302137381,2,0,0⟩,[355,505],by decide +kernel⟩
def b264 : Bucket HardinSingle.event := ⟨⟨302137382,2,0,0⟩,[3550,3700],by decide +kernel⟩
def b265 : Bucket HardinSingle.event := ⟨⟨303182389,1,0,0⟩,[1225],by decide +kernel⟩
def b266 : Bucket HardinSingle.event := ⟨⟨303182406,1,0,0⟩,[4850],by decide +kernel⟩
def b267 : Bucket HardinSingle.event := ⟨⟨303182662,1,0,0⟩,[5975],by decide +kernel⟩
def b268 : Bucket HardinSingle.event := ⟨⟨303186486,1,0,0⟩,[6150],by decide +kernel⟩
def b269 : Bucket HardinSingle.event := ⟨⟨303251765,2,0,0⟩,[930,980],by decide +kernel⟩
def b270 : Bucket HardinSingle.event := ⟨⟨303251782,2,0,0⟩,[5425,5475],by decide +kernel⟩
def b271 : Bucket HardinSingle.event := ⟨⟨303252038,3,0,0⟩,[6225,6275,6700],by decide +kernel⟩
def b272 : Bucket HardinSingle.event := ⟨⟨303255862,2,0,0⟩,[1455,1680],by decide +kernel⟩
def b273 : Bucket HardinSingle.event := ⟨⟨304300597,1,0,0⟩,[1155],by decide +kernel⟩
def b274 : Bucket HardinSingle.event := ⟨⟨304300870,2,0,0⟩,[6300,6725],by decide +kernel⟩
def b275 : Bucket HardinSingle.event := ⟨⟨304304694,1,0,0⟩,[3155],by decide +kernel⟩
def b276 : Bucket HardinSingle.event := ⟨⟨304370246,3,0,0⟩,[4555,4605,4980],by decide +kernel⟩
def b277 : Bucket HardinSingle.event := ⟨⟨305419078,1,0,0⟩,[5805],by decide +kernel⟩
def b278 : Bucket HardinSingle.event := ⟨⟨318771201,1,0,0⟩,[145],by decide +kernel⟩
def b279 : Bucket HardinSingle.event := ⟨⟨318840833,1,0,0⟩,[95],by decide +kernel⟩
def b280 : Bucket HardinSingle.event := ⟨⟨318844930,1,0,0⟩,[140],by decide +kernel⟩
def b281 : Bucket HardinSingle.event := ⟨⟨318844947,1,0,0⟩,[90],by decide +kernel⟩
def b282 : Bucket HardinSingle.event := ⟨⟨318844948,16,2,0⟩,[85,135],by decide +kernel⟩
def b283 : Bucket HardinSingle.event := ⟨⟨318844966,2,0,0⟩,[2875,2925],by decide +kernel⟩
def b284 : Bucket HardinSingle.event := ⟨⟨318845238,1,0,0⟩,[4900],by decide +kernel⟩
def b285 : Bucket HardinSingle.event := ⟨⟨318849045,3,0,0⟩,[680,780,880],by decide +kernel⟩
def b286 : Bucket HardinSingle.event := ⟨⟨318849046,5,0,0⟩,[4025,4125,4225,4450,4500],by decide +kernel⟩
def b287 : Bucket HardinSingle.event := ⟨⟨318914597,2,0,0⟩,[1030,1105],by decide +kernel⟩
def b288 : Bucket HardinSingle.event := ⟨⟨318914614,4,0,0⟩,[5525,5575,5650,5725],by decide +kernel⟩
def b289 : Bucket HardinSingle.event := ⟨⟨318918694,5,0,0⟩,[2105,2205,2305,2880,2930],by decide +kernel⟩
def b290 : Bucket HardinSingle.event := ⟨⟨319963702,1,0,0⟩,[6350],by decide +kernel⟩
def b291 : Bucket HardinSingle.event := ⟨⟨320033078,4,0,0⟩,[4655,4730,4805,4905],by decide +kernel⟩
def b292 : Bucket HardinSingle.event := ⟨⟨321081910,1,0,0⟩,[5880],by decide +kernel⟩
def b293 : Bucket HardinSingle.event := ⟨⟨335552514,1,0,0⟩,[795],by decide +kernel⟩
def b294 : Bucket HardinSingle.event := ⟨⟨335552515,1,0,0⟩,[895],by decide +kernel⟩
def b295 : Bucket HardinSingle.event := ⟨⟨335622146,1,0,0⟩,[695],by decide +kernel⟩
def b296 : Bucket HardinSingle.event := ⟨⟨335622163,2,0,0⟩,[395,545],by decide +kernel⟩
def b297 : Bucket HardinSingle.event := ⟨⟨335626243,2,0,0⟩,[790,890],by decide +kernel⟩
def b298 : Bucket HardinSingle.event := ⟨⟨335626260,3,0,0⟩,[390,540,690],by decide +kernel⟩
def b299 : Bucket HardinSingle.event := ⟨⟨335626261,33,5,0⟩,[385,535,685,785,885],by decide +kernel⟩
def g2 : List (Bucket HardinSingle.event) := [b200,b201,b202,b203,b204,b205,b206,b207,b208,b209,b210,b211,b212,b213,b214,b215,b216,b217,b218,b219,b220,b221,b222,b223,b224,b225,b226,b227,b228,b229,b230,b231,b232,b233,b234,b235,b236,b237,b238,b239,b240,b241,b242,b243,b244,b245,b246,b247,b248,b249,b250,b251,b252,b253,b254,b255,b256,b257,b258,b259,b260,b261,b262,b263,b264,b265,b266,b267,b268,b269,b270,b271,b272,b273,b274,b275,b276,b277,b278,b279,b280,b281,b282,b283,b284,b285,b286,b287,b288,b289,b290,b291,b292,b293,b294,b295,b296,b297,b298,b299]
theorem hm2 : HardinMask.cover (g2.flatMap Bucket.ids) = 0x20000010000010000000000002000002000000000000000000000000000000000000000000000000000000000000004000000000001000000800000400000200000000000000000040000040000000000008000008000000000000000000800000400000400000100001100000000000000000200000000000000000002000000000000000000400000000000100000080000000000020000000000008000004000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000001000000000000000000210000000000004000002000020000000800008000004000000200000000000880000000000210000110000080210842000001000000000000400000000000000000000000000000000000000000000421084000002000000000000042108400000200000000000000000000000020000000000000000000000000000000000000000000000000400000000000000000000000000000010000000000000000000000000000000000000400000000000000000000000040000040000000000000000000000000000002000000000000000004400000000000000000800000800000000000000000000000000000000000000000008400004200000000001080000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000800000000004000002100000000000000000400000210000000000000000002000022000000000000000000000000000000000000000000000000000000100000100000000000000000000000000000000000002000001080000000000000000000000000000004000000000022000000000008000000000000000000000000000000400000400000000000000000002000002000000000008000000200002000000080000000000440000000000108000088000040108420084210800000000000010842008421080000000000000000010842110000000000000000040000000000000021080000002100000000000000000020000000842010000080000000000000000000000008000008000000000001004210082108400000200842200000000000080108400 := by decide +kernel
theorem hl2 : (g2.flatMap Bucket.ids).length = 174 := by decide +kernel
end HardinVerified
namespace HardinVerified
open HistAudit
def b300 : Bucket HardinSingle.event := ⟨⟨335630358,7,0,0⟩,[3580,3730,4030,4130,4230,4455,4505],by decide +kernel⟩
def b301 : Bucket HardinSingle.event := ⟨⟨335695910,3,0,0⟩,[5205,5355,5605],by decide +kernel⟩
def b302 : Bucket HardinSingle.event := ⟨⟨352333827,2,0,0⟩,[4145,4520],by decide +kernel⟩
def b303 : Bucket HardinSingle.event := ⟨⟨352333828,1,0,0⟩,[4245],by decide +kernel⟩
def b304 : Bucket HardinSingle.event := ⟨⟨352403459,2,0,0⟩,[4045,4470],by decide +kernel⟩
def b305 : Bucket HardinSingle.event := ⟨⟨352403476,5,0,0⟩,[2245,2345,2970,3595,3745],by decide +kernel⟩
def b306 : Bucket HardinSingle.event := ⟨⟨352407556,3,0,0⟩,[4140,4240,4515],by decide +kernel⟩
def b307 : Bucket HardinSingle.event := ⟨⟨352407573,7,0,0⟩,[2240,2340,2965,3590,3740,4040,4465],by decide +kernel⟩
def b308 : Bucket HardinSingle.event := ⟨⟨352407574,54,10,0⟩,[2235,2335,2960,3585,3735,4035,4135,4235,4460,4510],by decide +kernel⟩
def b309 : Bucket HardinSingle.event := ⟨⟨570494977,1,0,0⟩,[46],by decide +kernel⟩
def b310 : Bucket HardinSingle.event := ⟨⟨570564626,1,0,0⟩,[41],by decide +kernel⟩
def b311 : Bucket HardinSingle.event := ⟨⟨570564643,8,1,0⟩,[36],by decide +kernel⟩
def b312 : Bucket HardinSingle.event := ⟨⟨570564661,1,0,0⟩,[575],by decide +kernel⟩
def b313 : Bucket HardinSingle.event := ⟨⟨570564933,1,0,0⟩,[526],by decide +kernel⟩
def b314 : Bucket HardinSingle.event := ⟨⟨570564934,1,0,0⟩,[1750],by decide +kernel⟩
def b315 : Bucket HardinSingle.event := ⟨⟨570565206,1,0,0⟩,[1701],by decide +kernel⟩
def b316 : Bucket HardinSingle.event := ⟨⟨570568741,1,0,0⟩,[850],by decide +kernel⟩
def b317 : Bucket HardinSingle.event := ⟨⟨570568758,1,0,0⟩,[2275],by decide +kernel⟩
def b318 : Bucket HardinSingle.event := ⟨⟨570634292,1,0,0⟩,[156],by decide +kernel⟩
def b319 : Bucket HardinSingle.event := ⟨⟨570634309,2,0,0⟩,[801,901],by decide +kernel⟩
def b320 : Bucket HardinSingle.event := ⟨⟨570634310,2,0,0⟩,[2550,2675],by decide +kernel⟩
def b321 : Bucket HardinSingle.event := ⟨⟨570634582,2,0,0⟩,[2226,2326],by decide +kernel⟩
def b322 : Bucket HardinSingle.event := ⟨⟨570634838,1,0,0⟩,[4751],by decide +kernel⟩
def b323 : Bucket HardinSingle.event := ⟨⟨570638389,2,0,0⟩,[430,580],by decide +kernel⟩
def b324 : Bucket HardinSingle.event := ⟨⟨570638390,2,0,0⟩,[3625,3775],by decide +kernel⟩
def b325 : Bucket HardinSingle.event := ⟨⟨571683397,1,0,0⟩,[1101],by decide +kernel⟩
def b326 : Bucket HardinSingle.event := ⟨⟨571683414,1,0,0⟩,[2501],by decide +kernel⟩
def b327 : Bucket HardinSingle.event := ⟨⟨571683670,1,0,0⟩,[4801],by decide +kernel⟩
def b328 : Bucket HardinSingle.event := ⟨⟨571752773,2,0,0⟩,[381,531],by decide +kernel⟩
def b329 : Bucket HardinSingle.event := ⟨⟨571752790,2,0,0⟩,[3576,3726],by decide +kernel⟩
def b330 : Bucket HardinSingle.event := ⟨⟨571753046,3,0,0⟩,[5201,5351,6201],by decide +kernel⟩
def b331 : Bucket HardinSingle.event := ⟨⟨571756870,2,0,0⟩,[1555,1755],by decide +kernel⟩
def b332 : Bucket HardinSingle.event := ⟨⟨572801605,1,0,0⟩,[956],by decide +kernel⟩
def b333 : Bucket HardinSingle.event := ⟨⟨572801878,2,0,0⟩,[5451,6251],by decide +kernel⟩
def b334 : Bucket HardinSingle.event := ⟨⟨572871254,3,0,0⟩,[1506,1706,3231],by decide +kernel⟩
def b335 : Bucket HardinSingle.event := ⟨⟨573920086,1,0,0⟩,[4581],by decide +kernel⟩
def b336 : Bucket HardinSingle.event := ⟨⟨587272193,1,0,0⟩,[195],by decide +kernel⟩
def b337 : Bucket HardinSingle.event := ⟨⟨587345938,1,0,0⟩,[190],by decide +kernel⟩
def b338 : Bucket HardinSingle.event := ⟨⟨587345939,1,0,0⟩,[115],by decide +kernel⟩
def b339 : Bucket HardinSingle.event := ⟨⟨587345956,16,2,0⟩,[110,185],by decide +kernel⟩
def b340 : Bucket HardinSingle.event := ⟨⟨587345974,2,0,0⟩,[2900,3050],by decide +kernel⟩
def b341 : Bucket HardinSingle.event := ⟨⟨587346246,2,0,0⟩,[4925,4950],by decide +kernel⟩
def b342 : Bucket HardinSingle.event := ⟨⟨587350053,2,0,0⟩,[705,855],by decide +kernel⟩
def b343 : Bucket HardinSingle.event := ⟨⟨587350054,3,0,0⟩,[4050,4200,4475],by decide +kernel⟩
def b344 : Bucket HardinSingle.event := ⟨⟨587415605,3,0,0⟩,[1055,1080,1130],by decide +kernel⟩
def b345 : Bucket HardinSingle.event := ⟨⟨587415622,5,0,0⟩,[5550,5625,5675,5750,5775],by decide +kernel⟩
def b346 : Bucket HardinSingle.event := ⟨⟨587419702,5,0,0⟩,[2130,2280,2630,2905,3055],by decide +kernel⟩
def b347 : Bucket HardinSingle.event := ⟨⟨588464710,2,0,0⟩,[6375,6425],by decide +kernel⟩
def b348 : Bucket HardinSingle.event := ⟨⟨588534086,5,0,0⟩,[4680,4780,4830,4930,4955],by decide +kernel⟩
def b349 : Bucket HardinSingle.event := ⟨⟨589582918,2,0,0⟩,[5905,5955],by decide +kernel⟩
def b350 : Bucket HardinSingle.event := ⟨⟨604053505,1,0,0⟩,[370],by decide +kernel⟩
def b351 : Bucket HardinSingle.event := ⟨⟨604053523,1,0,0⟩,[520],by decide +kernel⟩
def b352 : Bucket HardinSingle.event := ⟨⟨604057603,1,0,0⟩,[870],by decide +kernel⟩
def b353 : Bucket HardinSingle.event := ⟨⟨604123154,1,0,0⟩,[1045],by decide +kernel⟩
def b354 : Bucket HardinSingle.event := ⟨⟨604123171,1,0,0⟩,[1120],by decide +kernel⟩
def b355 : Bucket HardinSingle.event := ⟨⟨604127251,2,0,0⟩,[365,515],by decide +kernel⟩
def b356 : Bucket HardinSingle.event := ⟨⟨604127252,2,0,0⟩,[715,865],by decide +kernel⟩
def b357 : Bucket HardinSingle.event := ⟨⟨604127268,2,0,0⟩,[1040,1115],by decide +kernel⟩
def b358 : Bucket HardinSingle.event := ⟨⟨604127269,41,6,0⟩,[360,510,710,860,1035,1110],by decide +kernel⟩
def b359 : Bucket HardinSingle.event := ⟨⟨604131366,5,0,0⟩,[3555,3705,4055,4205,4480],by decide +kernel⟩
def b360 : Bucket HardinSingle.event := ⟨⟨604196918,6,0,0⟩,[5180,5330,5530,5580,5655,5730],by decide +kernel⟩
def b361 : Bucket HardinSingle.event := ⟨⟨620834818,1,0,0⟩,[3570],by decide +kernel⟩
def b362 : Bucket HardinSingle.event := ⟨⟨620834835,2,0,0⟩,[2220,2945],by decide +kernel⟩
def b363 : Bucket HardinSingle.event := ⟨⟨620834836,2,0,0⟩,[2320,3720],by decide +kernel⟩
def b364 : Bucket HardinSingle.event := ⟨⟨620838916,1,0,0⟩,[4220],by decide +kernel⟩
def b365 : Bucket HardinSingle.event := ⟨⟨620904467,2,0,0⟩,[2120,2895],by decide +kernel⟩
def b366 : Bucket HardinSingle.event := ⟨⟨620904484,3,0,0⟩,[5220,5370,5620],by decide +kernel⟩
def b367 : Bucket HardinSingle.event := ⟨⟨620908564,5,0,0⟩,[2215,2315,2940,3565,3715],by decide +kernel⟩
def b368 : Bucket HardinSingle.event := ⟨⟨620908565,3,0,0⟩,[4065,4215,4490],by decide +kernel⟩
def b369 : Bucket HardinSingle.event := ⟨⟨620908581,5,0,0⟩,[2115,2890,5215,5365,5615],by decide +kernel⟩
def b370 : Bucket HardinSingle.event := ⟨⟨620908582,77,13,0⟩,[2110,2210,2310,2885,2935,3560,3710,4060,4210,4485,5210,5360,5610],by decide +kernel⟩
def b371 : Bucket HardinSingle.event := ⟨⟨855777298,1,0,0⟩,[171],by decide +kernel⟩
def b372 : Bucket HardinSingle.event := ⟨⟨855846947,1,0,0⟩,[166],by decide +kernel⟩
def b373 : Bucket HardinSingle.event := ⟨⟨855846964,7,1,0⟩,[161],by decide +kernel⟩
def b374 : Bucket HardinSingle.event := ⟨⟨855846982,1,0,0⟩,[3100],by decide +kernel⟩
def b375 : Bucket HardinSingle.event := ⟨⟨855847254,1,0,0⟩,[2951],by decide +kernel⟩
def b376 : Bucket HardinSingle.event := ⟨⟨855851062,1,0,0⟩,[4400],by decide +kernel⟩
def b377 : Bucket HardinSingle.event := ⟨⟨855916613,2,0,0⟩,[806,906],by decide +kernel⟩
def b378 : Bucket HardinSingle.event := ⟨⟨855916630,3,0,0⟩,[4151,4251,4526],by decide +kernel⟩
def b379 : Bucket HardinSingle.event := ⟨⟨855920710,3,0,0⟩,[2555,2680,3105],by decide +kernel⟩
def b380 : Bucket HardinSingle.event := ⟨⟨856965718,1,0,0⟩,[5601],by decide +kernel⟩
def b381 : Bucket HardinSingle.event := ⟨⟨857035094,3,0,0⟩,[2231,2331,2956],by decide +kernel⟩
def b382 : Bucket HardinSingle.event := ⟨⟨858083926,1,0,0⟩,[4756],by decide +kernel⟩
def b383 : Bucket HardinSingle.event := ⟨⟨872554514,1,0,0⟩,[1095],by decide +kernel⟩
def b384 : Bucket HardinSingle.event := ⟨⟨872554531,1,0,0⟩,[1145],by decide +kernel⟩
def b385 : Bucket HardinSingle.event := ⟨⟨872558611,2,0,0⟩,[445,595],by decide +kernel⟩
def b386 : Bucket HardinSingle.event := ⟨⟨872628259,2,0,0⟩,[1090,1140],by decide +kernel⟩
def b387 : Bucket HardinSingle.event := ⟨⟨872628260,3,0,0⟩,[440,590,1065],by decide +kernel⟩
def b388 : Bucket HardinSingle.event := ⟨⟨872628277,33,5,0⟩,[435,585,1060,1085,1135],by decide +kernel⟩
def b389 : Bucket HardinSingle.event := ⟨⟨872632374,3,0,0⟩,[3630,3780,4405],by decide +kernel⟩
def b390 : Bucket HardinSingle.event := ⟨⟨872697926,7,0,0⟩,[5255,5405,5555,5630,5680,5755,5780],by decide +kernel⟩
def b391 : Bucket HardinSingle.event := ⟨⟨889335826,1,0,0⟩,[5195],by decide +kernel⟩
def b392 : Bucket HardinSingle.event := ⟨⟨889335827,1,0,0⟩,[3070],by decide +kernel⟩
def b393 : Bucket HardinSingle.event := ⟨⟨889335843,1,0,0⟩,[5595],by decide +kernel⟩
def b394 : Bucket HardinSingle.event := ⟨⟨889335844,2,0,0⟩,[2645,5345],by decide +kernel⟩
def b395 : Bucket HardinSingle.event := ⟨⟨889339924,4,0,0⟩,[2295,3645,3795,4420],by decide +kernel⟩
def b396 : Bucket HardinSingle.event := ⟨⟨889405475,2,0,0⟩,[5545,5745],by decide +kernel⟩
def b397 : Bucket HardinSingle.event := ⟨⟨889405492,1,0,0⟩,[5670],by decide +kernel⟩
def b398 : Bucket HardinSingle.event := ⟨⟨889409572,5,0,0⟩,[2640,3065,5190,5340,5590],by decide +kernel⟩
def b399 : Bucket HardinSingle.event := ⟨⟨889409573,6,0,0⟩,[2140,2290,2915,3640,3790,4415],by decide +kernel⟩
def g3 : List (Bucket HardinSingle.event) := [b300,b301,b302,b303,b304,b305,b306,b307,b308,b309,b310,b311,b312,b313,b314,b315,b316,b317,b318,b319,b320,b321,b322,b323,b324,b325,b326,b327,b328,b329,b330,b331,b332,b333,b334,b335,b336,b337,b338,b339,b340,b341,b342,b343,b344,b345,b346,b347,b348,b349,b350,b351,b352,b353,b354,b355,b356,b357,b358,b359,b360,b361,b362,b363,b364,b365,b366,b367,b368,b369,b370,b371,b372,b373,b374,b375,b376,b377,b378,b379,b380,b381,b382,b383,b384,b385,b386,b387,b388,b389,b390,b391,b392,b393,b394,b395,b396,b397,b398,b399]
theorem hm3 : HardinMask.cover (g3.flatMap Bucket.ids) = 0x20000000000008000000000000000000000000000000800000000000200000000000000000000000000000000000000000000000000000000000008000000000002000000000000000000000000000000108000084200040000000000010840008000004210842208401000000842000400000000000000000008000000000020000000042108821004000000000000000000800000001084220840100000000000000000000000000000000000000000000000000000000840000420000000000000000000000040000002000010000010800000000000000001000000000000000000000000200000000000004108420004210842108000000010802100000000000000000000000000000000000008210840108421000000000000821084000000000000000210842108400000000000000000000000000000000000000000000000000000000008401080000002108441084200000000000000210042000000084211042108000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000210000000420084000000000000000000042110821080000802108420000000000000000000000000000000000000000000000000010800000021004000000000000000000840000000000020000000000000000000000000000000000000021088410840008401080000002108841084000000000000000010040108400000000000000000000000000000000000000000000000000000000000000000000000000000000000000008400000000004200000000000000000000000000000000000080000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021084010840208421000210802108000000000000000000100000000000042000000042108400000000004200000000000000000000084200000000000000000000000000084210800000000008410840000000000000002108400000000000200421000000000000000000000000000000000000000008420008421000000000084000000000000000421000000000 := by decide +kernel
theorem hl3 : (g3.flatMap Bucket.ids).length = 247 := by decide +kernel
end HardinVerified
namespace HardinVerified
open HistAudit
def b400 : Bucket HardinSingle.event := ⟨⟨889409589,3,0,0⟩,[5540,5665,5740],by decide +kernel⟩
def b401 : Bucket HardinSingle.event := ⟨⟨889409590,82,14,0⟩,[2135,2285,2635,2910,3060,3635,3785,4410,5185,5335,5535,5585,5660,5735],by decide +kernel⟩
def b402 : Bucket HardinSingle.event := ⟨⟨1141059619,2,0,0⟩,[821,921],by decide +kernel⟩
def b403 : Bucket HardinSingle.event := ⟨⟨1141129268,2,0,0⟩,[816,916],by decide +kernel⟩
def b404 : Bucket HardinSingle.event := ⟨⟨1141129285,11,2,0⟩,[811,911],by decide +kernel⟩
def b405 : Bucket HardinSingle.event := ⟨⟨1141198934,3,0,0⟩,[4156,4256,4531],by decide +kernel⟩
def b406 : Bucket HardinSingle.event := ⟨⟨1157836835,2,0,0⟩,[5645,5795],by decide +kernel⟩
def b407 : Bucket HardinSingle.event := ⟨⟨1157836852,1,0,0⟩,[5695],by decide +kernel⟩
def b408 : Bucket HardinSingle.event := ⟨⟨1157840932,5,0,0⟩,[2570,2695,3120,5270,5420],by decide +kernel⟩
def b409 : Bucket HardinSingle.event := ⟨⟨1157910580,3,0,0⟩,[5640,5690,5790],by decide +kernel⟩
def b410 : Bucket HardinSingle.event := ⟨⟨1157910581,7,0,0⟩,[2565,2690,3115,5265,5415,5565,5765],by decide +kernel⟩
def b411 : Bucket HardinSingle.event := ⟨⟨1157910598,54,10,0⟩,[2560,2685,3110,5260,5410,5560,5635,5685,5760,5785],by decide +kernel⟩
def b412 : Bucket HardinSingle.event := ⟨⟨1426341940,3,0,0⟩,[4171,4271,4546],by decide +kernel⟩
def b413 : Bucket HardinSingle.event := ⟨⟨1426411589,3,0,0⟩,[4166,4266,4541],by decide +kernel⟩
def b414 : Bucket HardinSingle.event := ⟨⟨1426411606,13,3,0⟩,[4161,4261,4536],by decide +kernel⟩
def b415 : Bucket HardinSingle.event := ⟨⟨4297064961,1,0,0⟩,[34],by decide +kernel⟩
def b416 : Bucket HardinSingle.event := ⟨⟨4297065217,1,0,0⟩,[154],by decide +kernel⟩
def b417 : Bucket HardinSingle.event := ⟨⟨4297065489,1,0,0⟩,[429],by decide +kernel⟩
def b418 : Bucket HardinSingle.event := ⟨⟨4297065762,1,0,0⟩,[1604],by decide +kernel⟩
def b419 : Bucket HardinSingle.event := ⟨⟨4297065763,1,0,0⟩,[2054],by decide +kernel⟩
def b420 : Bucket HardinSingle.event := ⟨⟨4298179345,1,0,0⟩,[109],by decide +kernel⟩
def b421 : Bucket HardinSingle.event := ⟨⟨4298179601,1,0,0⟩,[1054],by decide +kernel⟩
def b422 : Bucket HardinSingle.event := ⟨⟨4298179873,1,0,0⟩,[2129],by decide +kernel⟩
def b423 : Bucket HardinSingle.event := ⟨⟨4298179891,1,0,0⟩,[2754],by decide +kernel⟩
def b424 : Bucket HardinSingle.event := ⟨⟨4298183715,1,0,0⟩,[754],by decide +kernel⟩
def b425 : Bucket HardinSingle.event := ⟨⟨4298183971,1,0,0⟩,[3329],by decide +kernel⟩
def b426 : Bucket HardinSingle.event := ⟨⟨4298183988,1,0,0⟩,[2454],by decide +kernel⟩
def b427 : Bucket HardinSingle.event := ⟨⟨4299297826,1,0,0⟩,[284],by decide +kernel⟩
def b428 : Bucket HardinSingle.event := ⟨⟨4299298082,1,0,0⟩,[6104],by decide +kernel⟩
def b429 : Bucket HardinSingle.event := ⟨⟨4299298099,2,0,0⟩,[3479,3879],by decide +kernel⟩
def b430 : Bucket HardinSingle.event := ⟨⟨4299301923,1,0,0⟩,[334],by decide +kernel⟩
def b431 : Bucket HardinSingle.event := ⟨⟨4299302179,1,0,0⟩,[6654],by decide +kernel⟩
def b432 : Bucket HardinSingle.event := ⟨⟨4299302196,2,0,0⟩,[3529,5154],by decide +kernel⟩
def b433 : Bucket HardinSingle.event := ⟨⟨4300416307,2,0,0⟩,[1384,1934],by decide +kernel⟩
def b434 : Bucket HardinSingle.event := ⟨⟨4300420404,1,0,0⟩,[1434],by decide +kernel⟩
def b435 : Bucket HardinSingle.event := ⟨⟨4565631521,1,0,0⟩,[33],by decide +kernel⟩
def b436 : Bucket HardinSingle.event := ⟨⟨4565631793,1,0,0⟩,[153],by decide +kernel⟩
def b437 : Bucket HardinSingle.event := ⟨⟨4565632049,1,0,0⟩,[379],by decide +kernel⟩
def b438 : Bucket HardinSingle.event := ⟨⟨4565632066,1,0,0⟩,[428],by decide +kernel⟩
def b439 : Bucket HardinSingle.event := ⟨⟨4565632067,1,0,0⟩,[478],by decide +kernel⟩
def b440 : Bucket HardinSingle.event := ⟨⟨4565632322,1,0,0⟩,[1554],by decide +kernel⟩
def b441 : Bucket HardinSingle.event := ⟨⟨4565632339,2,0,0⟩,[1603,2053],by decide +kernel⟩
def b442 : Bucket HardinSingle.event := ⟨⟨4565632340,1,0,0⟩,[1653],by decide +kernel⟩
def b443 : Bucket HardinSingle.event := ⟨⟨4566680353,1,0,0⟩,[84],by decide +kernel⟩
def b444 : Bucket HardinSingle.event := ⟨⟨4566680609,1,0,0⟩,[1029],by decide +kernel⟩
def b445 : Bucket HardinSingle.event := ⟨⟨4566680881,1,0,0⟩,[2104],by decide +kernel⟩
def b446 : Bucket HardinSingle.event := ⟨⟨4566680899,1,0,0⟩,[2729],by decide +kernel⟩
def b447 : Bucket HardinSingle.event := ⟨⟨4566750002,1,0,0⟩,[108],by decide +kernel⟩
def b448 : Bucket HardinSingle.event := ⟨⟨4566750274,1,0,0⟩,[1053],by decide +kernel⟩
def b449 : Bucket HardinSingle.event := ⟨⟨4566750275,2,0,0⟩,[703,753],by decide +kernel⟩
def b450 : Bucket HardinSingle.event := ⟨⟨4566750530,1,0,0⟩,[4679],by decide +kernel⟩
def b451 : Bucket HardinSingle.event := ⟨⟨4566750547,2,0,0⟩,[2128,3328],by decide +kernel⟩
def b452 : Bucket HardinSingle.event := ⟨⟨4566750548,4,0,0⟩,[2178,2403,2453,2753],by decide +kernel⟩
def b453 : Bucket HardinSingle.event := ⟨⟨4567798834,1,0,0⟩,[259],by decide +kernel⟩
def b454 : Bucket HardinSingle.event := ⟨⟨4567799090,1,0,0⟩,[6079],by decide +kernel⟩
def b455 : Bucket HardinSingle.event := ⟨⟨4567799107,2,0,0⟩,[3454,3854],by decide +kernel⟩
def b456 : Bucket HardinSingle.event := ⟨⟨4567868483,2,0,0⟩,[283,333],by decide +kernel⟩
def b457 : Bucket HardinSingle.event := ⟨⟨4567868755,2,0,0⟩,[6103,6653],by decide +kernel⟩
def b458 : Bucket HardinSingle.event := ⟨⟨4567868756,5,0,0⟩,[3478,3528,3878,5103,5153],by decide +kernel⟩
def b459 : Bucket HardinSingle.event := ⟨⟨4568917315,2,0,0⟩,[1359,1909],by decide +kernel⟩
def b460 : Bucket HardinSingle.event := ⟨⟨4568986964,3,0,0⟩,[1383,1433,1933],by decide +kernel⟩
def b461 : Bucket HardinSingle.event := ⟨⟨4582416931,9,1,0⟩,[32],by decide +kernel⟩
def b462 : Bucket HardinSingle.event := ⟨⟨4582416949,1,0,0⟩,[475],by decide +kernel⟩
def b463 : Bucket HardinSingle.event := ⟨⟨4582417204,9,1,0⟩,[152],by decide +kernel⟩
def b464 : Bucket HardinSingle.event := ⟨⟨4582417221,2,0,0⟩,[426,476],by decide +kernel⟩
def b465 : Bucket HardinSingle.event := ⟨⟨4582417222,3,0,0⟩,[1600,1650,2050],by decide +kernel⟩
def b466 : Bucket HardinSingle.event := ⟨⟨4582417459,1,0,0⟩,[954],by decide +kernel⟩
def b467 : Bucket HardinSingle.event := ⟨⟨4582417476,2,0,0⟩,[378,953],by decide +kernel⟩
def b468 : Bucket HardinSingle.event := ⟨⟨4582417477,30,4,0⟩,[377,427,477,952],by decide +kernel⟩
def b469 : Bucket HardinSingle.event := ⟨⟨4582417494,4,0,0⟩,[1551,1601,1651,2051],by decide +kernel⟩
def b470 : Bucket HardinSingle.event := ⟨⟨4582417732,3,0,0⟩,[1504,3229,4579],by decide +kernel⟩
def b471 : Bucket HardinSingle.event := ⟨⟨4582417749,4,0,0⟩,[1503,1553,3228,4578],by decide +kernel⟩
def b472 : Bucket HardinSingle.event := ⟨⟨4582417750,45,7,0⟩,[1502,1552,1602,1652,2052,3227,4577],by decide +kernel⟩
def b473 : Bucket HardinSingle.event := ⟨⟨4582421029,1,0,0⟩,[750],by decide +kernel⟩
def b474 : Bucket HardinSingle.event := ⟨⟨4582421046,1,0,0⟩,[2175],by decide +kernel⟩
def b475 : Bucket HardinSingle.event := ⟨⟨4582421302,1,0,0⟩,[3325],by decide +kernel⟩
def b476 : Bucket HardinSingle.event := ⟨⟨4582486580,1,0,0⟩,[106],by decide +kernel⟩
def b477 : Bucket HardinSingle.event := ⟨⟨4582486597,2,0,0⟩,[701,751],by decide +kernel⟩
def b478 : Bucket HardinSingle.event := ⟨⟨4582486598,2,0,0⟩,[2400,2450],by decide +kernel⟩
def b479 : Bucket HardinSingle.event := ⟨⟨4582486853,1,0,0⟩,[1051],by decide +kernel⟩
def b480 : Bucket HardinSingle.event := ⟨⟨4582486870,3,0,0⟩,[2126,2176,3326],by decide +kernel⟩
def b481 : Bucket HardinSingle.event := ⟨⟨4582487126,2,0,0⟩,[4676,5901],by decide +kernel⟩
def b482 : Bucket HardinSingle.event := ⟨⟨4582490677,2,0,0⟩,[280,330],by decide +kernel⟩
def b483 : Bucket HardinSingle.event := ⟨⟨4582490678,2,0,0⟩,[3475,3525],by decide +kernel⟩
def b484 : Bucket HardinSingle.event := ⟨⟨4582490950,2,0,0⟩,[6100,6650],by decide +kernel⟩
def b485 : Bucket HardinSingle.event := ⟨⟨4583466019,1,0,0⟩,[1204],by decide +kernel⟩
def b486 : Bucket HardinSingle.event := ⟨⟨4583466291,1,0,0⟩,[4704],by decide +kernel⟩
def b487 : Bucket HardinSingle.event := ⟨⟨4583466292,1,0,0⟩,[3304],by decide +kernel⟩
def b488 : Bucket HardinSingle.event := ⟨⟨4583531315,1,0,0⟩,[83],by decide +kernel⟩
def b489 : Bucket HardinSingle.event := ⟨⟨4583531587,2,0,0⟩,[1028,1203],by decide +kernel⟩
def b490 : Bucket HardinSingle.event := ⟨⟨4583531588,1,0,0⟩,[678],by decide +kernel⟩
def b491 : Bucket HardinSingle.event := ⟨⟨4583531843,2,0,0⟩,[4654,5929],by decide +kernel⟩
def b492 : Bucket HardinSingle.event := ⟨⟨4583531860,3,0,0⟩,[2103,3303,4703],by decide +kernel⟩
def b493 : Bucket HardinSingle.event := ⟨⟨4583531861,2,0,0⟩,[2378,2728],by decide +kernel⟩
def b494 : Bucket HardinSingle.event := ⟨⟨4583535412,16,2,0⟩,[82,107],by decide +kernel⟩
def b495 : Bucket HardinSingle.event := ⟨⟨4583535430,2,0,0⟩,[2725,2750],by decide +kernel⟩
def b496 : Bucket HardinSingle.event := ⟨⟨4583535685,46,6,0⟩,[677,702,752,1027,1052,1202],by decide +kernel⟩
def b497 : Bucket HardinSingle.event := ⟨⟨4583535702,5,0,0⟩,[2376,2401,2451,2726,2751],by decide +kernel⟩
def b498 : Bucket HardinSingle.event := ⟨⟨4583535940,2,0,0⟩,[5879,5904],by decide +kernel⟩
def b499 : Bucket HardinSingle.event := ⟨⟨4583535957,5,0,0⟩,[4653,4678,5878,5903,5928],by decide +kernel⟩
def g4 : List (Bucket HardinSingle.event) := [b400,b401,b402,b403,b404,b405,b406,b407,b408,b409,b410,b411,b412,b413,b414,b415,b416,b417,b418,b419,b420,b421,b422,b423,b424,b425,b426,b427,b428,b429,b430,b431,b432,b433,b434,b435,b436,b437,b438,b439,b440,b441,b442,b443,b444,b445,b446,b447,b448,b449,b450,b451,b452,b453,b454,b455,b456,b457,b458,b459,b460,b461,b462,b463,b464,b465,b466,b467,b468,b469,b470,b471,b472,b473,b474,b475,b476,b477,b478,b479,b480,b481,b482,b483,b484,b485,b486,b487,b488,b489,b490,b491,b492,b493,b494,b495,b496,b497,b498,b499]
theorem hm4 : HardinMask.cover (g4.flatMap Bucket.ids) = 0x64000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000190000080000000000000000000000000000000000003000001a00000c00000000000000000000842000021000010800000000084200002100021080000000000020000210000108000000000000000000000000000108400000000000000000080000000000000004210000000000000000002000000060000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800000d000006000000000000000000e000000042108000000000000000000000000000004000000000000000000000000000000000084210000000000000000000008421000000000000000000000000000000000000000000000000000000000000000000000c000004000000000000000020000000000000000000000000000000000000800000000000000000000000003200000000000c8000040000000000000000000000000000003600001800000000000000000380000000000000000000000000108400000000000100000000000000000000000000000000000004000000000000000000000000000000000000006c00003600000008420000000000008000000000000000421000000000000000000000000006c00000000000b000005000000000000000000000020000000000000000000000000058000000000834000018000000000007c000000000000000000000000000060000020000000000000000000000000000000000000000000000000000000000000003c00000000001f000000000007800000000001c00000000000000006000000000001800000800000000000000000000000000000000000001c0000000000000000000000000000000000007800003800000000000000000700000002108000000000000000000000210800000000000007c00000000000e00000600000000000000000000000000000000000000000000000007800000000003c00000000000e0000000000640000000000190000080000000000000000000000000700000000003c00001c00000000000700000000 := by decide +kernel
theorem hl4 : (g4.flatMap Bucket.ids).length = 217 := by decide +kernel
end HardinVerified
namespace HardinVerified
open HistAudit
def b500 : Bucket HardinSingle.event := ⟨⟨4583535958,108,16,0⟩,[2102,2127,2177,2377,2402,2452,2727,2752,3302,3327,4652,4677,4702,5877,5902,5927],by decide +kernel⟩
def b501 : Bucket HardinSingle.event := ⟨⟨4583539510,2,0,0⟩,[3850,3875],by decide +kernel⟩
def b502 : Bucket HardinSingle.event := ⟨⟨4583605061,3,0,0⟩,[256,281,331],by decide +kernel⟩
def b503 : Bucket HardinSingle.event := ⟨⟨4583605078,5,0,0⟩,[3451,3476,3526,3851,3876],by decide +kernel⟩
def b504 : Bucket HardinSingle.event := ⟨⟨4583605334,7,0,0⟩,[5076,5101,5151,6076,6101,6626,6651],by decide +kernel⟩
def b505 : Bucket HardinSingle.event := ⟨⟨4583609158,5,0,0⟩,[1355,1380,1430,1905,1930],by decide +kernel⟩
def b506 : Bucket HardinSingle.event := ⟨⟨4584580147,2,0,0⟩,[234,609],by decide +kernel⟩
def b507 : Bucket HardinSingle.event := ⟨⟨4584580403,2,0,0⟩,[6054,6679],by decide +kernel⟩
def b508 : Bucket HardinSingle.event := ⟨⟨4584580420,2,0,0⟩,[3429,3829],by decide +kernel⟩
def b509 : Bucket HardinSingle.event := ⟨⟨4584584500,2,0,0⟩,[6604,6629],by decide +kernel⟩
def b510 : Bucket HardinSingle.event := ⟨⟨4584649796,3,0,0⟩,[233,258,608],by decide +kernel⟩
def b511 : Bucket HardinSingle.event := ⟨⟨4584650068,5,0,0⟩,[6053,6078,6603,6628,6678],by decide +kernel⟩
def b512 : Bucket HardinSingle.event := ⟨⟨4584650069,7,0,0⟩,[3428,3453,3828,3853,5053,5078,6128],by decide +kernel⟩
def b513 : Bucket HardinSingle.event := ⟨⟨4584653893,33,5,0⟩,[232,257,282,332,607],by decide +kernel⟩
def b514i0 : List ℕ := [3427,3452,3477,3527,3827,3852,3877,5052,5077,5102,5152,6052,6077,6102,6127,6602,6627,6652]
theorem b514h0 : collect HardinSingle.event 4584654166 b514i0=some (117,18,0) := by decide +kernel
def b514i1 : List ℕ := [6677]
theorem b514h1 : collect HardinSingle.event 4584654166 b514i1=some (6,1,0) := by decide +kernel
def b514 : Bucket HardinSingle.event := ⟨⟨4584654166,123,19,0⟩,b514i0++b514i1,(collect_append b514i0 (b514i1) b514h0 b514h1)⟩
def b515 : Bucket HardinSingle.event := ⟨⟨4584723542,7,0,0⟩,[1331,1356,1381,1431,1881,1906,1931],by decide +kernel⟩
def b516 : Bucket HardinSingle.event := ⟨⟨4585698628,5,0,0⟩,[1309,1334,1859,1884,3134],by decide +kernel⟩
def b517 : Bucket HardinSingle.event := ⟨⟨4585768277,7,0,0⟩,[1308,1333,1358,1858,1883,1908,3133],by decide +kernel⟩
def b518 : Bucket HardinSingle.event := ⟨⟨4585772374,54,10,0⟩,[1307,1332,1357,1382,1432,1857,1882,1907,1932,3132],by decide +kernel⟩
def b519 : Bucket HardinSingle.event := ⟨⟨4599202341,1,0,0⟩,[630],by decide +kernel⟩
def b520 : Bucket HardinSingle.event := ⟨⟨4599202342,1,0,0⟩,[3900],by decide +kernel⟩
def b521 : Bucket HardinSingle.event := ⟨⟨4599202614,1,0,0⟩,[6175],by decide +kernel⟩
def b522 : Bucket HardinSingle.event := ⟨⟨4599271990,2,0,0⟩,[1480,1955],by decide +kernel⟩
def b523 : Bucket HardinSingle.event := ⟨⟨4600320822,2,0,0⟩,[3180,3205],by decide +kernel⟩
def b524 : Bucket HardinSingle.event := ⟨⟨4615979557,1,0,0⟩,[1205],by decide +kernel⟩
def b525 : Bucket HardinSingle.event := ⟨⟨4615979830,1,0,0⟩,[6400],by decide +kernel⟩
def b526 : Bucket HardinSingle.event := ⟨⟨4615983654,1,0,0⟩,[3305],by decide +kernel⟩
def b527 : Bucket HardinSingle.event := ⟨⟨4616049206,1,0,0⟩,[4705],by decide +kernel⟩
def b528 : Bucket HardinSingle.event := ⟨⟨4617098038,1,0,0⟩,[5930],by decide +kernel⟩
def b529 : Bucket HardinSingle.event := ⟨⟨4632760870,1,0,0⟩,[6205],by decide +kernel⟩
def b530 : Bucket HardinSingle.event := ⟨⟨4865392641,1,0,0⟩,[21],by decide +kernel⟩
def b531 : Bucket HardinSingle.event := ⟨⟨4866580481,1,0,0⟩,[16],by decide +kernel⟩
def b532 : Bucket HardinSingle.event := ⟨⟨4866580771,9,1,0⟩,[11],by decide +kernel⟩
def b533 : Bucket HardinSingle.event := ⟨⟨4866580789,1,0,0⟩,[550],by decide +kernel⟩
def b534 : Bucket HardinSingle.event := ⟨⟨4866581061,1,0,0⟩,[501],by decide +kernel⟩
def b535 : Bucket HardinSingle.event := ⟨⟨4866581062,1,0,0⟩,[1725],by decide +kernel⟩
def b536 : Bucket HardinSingle.event := ⟨⟨4866581317,1,0,0⟩,[976],by decide +kernel⟩
def b537 : Bucket HardinSingle.event := ⟨⟨4866581334,1,0,0⟩,[1676],by decide +kernel⟩
def b538 : Bucket HardinSingle.event := ⟨⟨4866581590,1,0,0⟩,[4601],by decide +kernel⟩
def b539 : Bucket HardinSingle.event := ⟨⟨4866584869,1,0,0⟩,[825],by decide +kernel⟩
def b540 : Bucket HardinSingle.event := ⟨⟨4866584886,1,0,0⟩,[2250],by decide +kernel⟩
def b541 : Bucket HardinSingle.event := ⟨⟨4866650420,1,0,0⟩,[131],by decide +kernel⟩
def b542 : Bucket HardinSingle.event := ⟨⟨4866650437,2,0,0⟩,[776,876],by decide +kernel⟩
def b543 : Bucket HardinSingle.event := ⟨⟨4866650438,2,0,0⟩,[2525,2650],by decide +kernel⟩
def b544 : Bucket HardinSingle.event := ⟨⟨4866650710,2,0,0⟩,[2201,2301],by decide +kernel⟩
def b545 : Bucket HardinSingle.event := ⟨⟨4866650966,1,0,0⟩,[4726],by decide +kernel⟩
def b546 : Bucket HardinSingle.event := ⟨⟨4866654517,2,0,0⟩,[405,555],by decide +kernel⟩
def b547 : Bucket HardinSingle.event := ⟨⟨4866654518,2,0,0⟩,[3600,3750],by decide +kernel⟩
def b548 : Bucket HardinSingle.event := ⟨⟨4867699252,1,0,0⟩,[181],by decide +kernel⟩
def b549 : Bucket HardinSingle.event := ⟨⟨4867699270,1,0,0⟩,[2775],by decide +kernel⟩
def b550 : Bucket HardinSingle.event := ⟨⟨4867699525,3,0,0⟩,[1076,1126,1226],by decide +kernel⟩
def b551 : Bucket HardinSingle.event := ⟨⟨4867699542,2,0,0⟩,[2476,2626],by decide +kernel⟩
def b552 : Bucket HardinSingle.event := ⟨⟨4867699798,5,0,0⟩,[4776,4826,4851,5951,5976],by decide +kernel⟩
def b553 : Bucket HardinSingle.event := ⟨⟨4867703350,1,0,0⟩,[3925],by decide +kernel⟩
def b554 : Bucket HardinSingle.event := ⟨⟨4867768901,3,0,0⟩,[356,506,631],by decide +kernel⟩
def b555 : Bucket HardinSingle.event := ⟨⟨4867768918,3,0,0⟩,[3551,3701,3901],by decide +kernel⟩
def b556 : Bucket HardinSingle.event := ⟨⟨4867769174,4,0,0⟩,[5176,5326,6151,6176],by decide +kernel⟩
def b557 : Bucket HardinSingle.event := ⟨⟨4867772998,3,0,0⟩,[1530,1730,1980],by decide +kernel⟩
def b558 : Bucket HardinSingle.event := ⟨⟨4868817733,3,0,0⟩,[931,981,1156],by decide +kernel⟩
def b559 : Bucket HardinSingle.event := ⟨⟨4868818006,7,0,0⟩,[5426,5476,6226,6276,6301,6701,6726],by decide +kernel⟩
def b560 : Bucket HardinSingle.event := ⟨⟨4868887382,7,0,0⟩,[1456,1481,1681,1956,3156,3181,3206],by decide +kernel⟩
def b561 : Bucket HardinSingle.event := ⟨⟨4869936214,4,0,0⟩,[4556,4606,4981,5806],by decide +kernel⟩
def b562 : Bucket HardinSingle.event := ⟨⟨4882169857,1,0,0⟩,[70],by decide +kernel⟩
def b563 : Bucket HardinSingle.event := ⟨⟨4883361793,1,0,0⟩,[65],by decide +kernel⟩
def b564 : Bucket HardinSingle.event := ⟨⟨4883362084,9,1,0⟩,[60],by decide +kernel⟩
def b565 : Bucket HardinSingle.event := ⟨⟨4883362102,1,0,0⟩,[2850],by decide +kernel⟩
def b566 : Bucket HardinSingle.event := ⟨⟨4883362374,1,0,0⟩,[4875],by decide +kernel⟩
def b567 : Bucket HardinSingle.event := ⟨⟨4883362630,1,0,0⟩,[6000],by decide +kernel⟩
def b568 : Bucket HardinSingle.event := ⟨⟨4883366181,2,0,0⟩,[655,830],by decide +kernel⟩
def b569 : Bucket HardinSingle.event := ⟨⟨4883366182,3,0,0⟩,[4000,4175,4425],by decide +kernel⟩
def b570 : Bucket HardinSingle.event := ⟨⟨4883431733,1,0,0⟩,[1005],by decide +kernel⟩
def b571 : Bucket HardinSingle.event := ⟨⟨4883431750,2,0,0⟩,[5500,5700],by decide +kernel⟩
def b572 : Bucket HardinSingle.event := ⟨⟨4883435830,3,0,0⟩,[2080,2255,2855],by decide +kernel⟩
def b573 : Bucket HardinSingle.event := ⟨⟨4884480565,3,0,0⟩,[1180,1230,1255],by decide +kernel⟩
def b574 : Bucket HardinSingle.event := ⟨⟨4884480838,5,0,0⟩,[6325,6450,6475,6750,6775],by decide +kernel⟩
def b575 : Bucket HardinSingle.event := ⟨⟨4884484662,2,0,0⟩,[3255,3355],by decide +kernel⟩
def b576 : Bucket HardinSingle.event := ⟨⟨4884550214,4,0,0⟩,[4630,4855,4880,5005],by decide +kernel⟩
def b577 : Bucket HardinSingle.event := ⟨⟨4885599046,6,0,0⟩,[5830,5855,5980,6005,6505,6530],by decide +kernel⟩
def b578 : Bucket HardinSingle.event := ⟨⟨4898951169,1,0,0⟩,[670],by decide +kernel⟩
def b579 : Bucket HardinSingle.event := ⟨⟨4900139009,1,0,0⟩,[245],by decide +kernel⟩
def b580 : Bucket HardinSingle.event := ⟨⟨4900139299,1,0,0⟩,[970],by decide +kernel⟩
def b581 : Bucket HardinSingle.event := ⟨⟨4900143106,1,0,0⟩,[665],by decide +kernel⟩
def b582 : Bucket HardinSingle.event := ⟨⟨4900143107,1,0,0⟩,[840],by decide +kernel⟩
def b583 : Bucket HardinSingle.event := ⟨⟨4900143396,2,0,0⟩,[240,965],by decide +kernel⟩
def b584 : Bucket HardinSingle.event := ⟨⟨4900143397,30,4,0⟩,[235,660,835,960],by decide +kernel⟩
def b585 : Bucket HardinSingle.event := ⟨⟨4900147494,4,0,0⟩,[3430,4005,4180,4430],by decide +kernel⟩
def b586 : Bucket HardinSingle.event := ⟨⟨4900213046,2,0,0⟩,[5055,5455],by decide +kernel⟩
def b587 : Bucket HardinSingle.event := ⟨⟨4901261878,5,0,0⟩,[6055,6155,6255,6355,6605],by decide +kernel⟩
def b588 : Bucket HardinSingle.event := ⟨⟨4915732482,1,0,0⟩,[4020],by decide +kernel⟩
def b589 : Bucket HardinSingle.event := ⟨⟨4915732483,1,0,0⟩,[4445],by decide +kernel⟩
def b590 : Bucket HardinSingle.event := ⟨⟨4916920322,1,0,0⟩,[3445],by decide +kernel⟩
def b591 : Bucket HardinSingle.event := ⟨⟨4916920612,3,0,0⟩,[1520,1720,4770],by decide +kernel⟩
def b592 : Bucket HardinSingle.event := ⟨⟨4916924419,2,0,0⟩,[4015,4440],by decide +kernel⟩
def b593 : Bucket HardinSingle.event := ⟨⟨4916924420,1,0,0⟩,[4190],by decide +kernel⟩
def b594 : Bucket HardinSingle.event := ⟨⟨4916924709,4,0,0⟩,[1515,1715,3440,4765],by decide +kernel⟩
def b595 : Bucket HardinSingle.event := ⟨⟨4916924710,45,7,0⟩,[1510,1710,3435,4010,4185,4435,4760],by decide +kernel⟩
def b596 : Bucket HardinSingle.event := ⟨⟨5150674945,1,0,0⟩,[146],by decide +kernel⟩
def b597 : Bucket HardinSingle.event := ⟨⟨5151793153,1,0,0⟩,[96],by decide +kernel⟩
def b598 : Bucket HardinSingle.event := ⟨⟨5151862802,1,0,0⟩,[141],by decide +kernel⟩
def b599 : Bucket HardinSingle.event := ⟨⟨5151863075,1,0,0⟩,[91],by decide +kernel⟩
def g5 : List (Bucket HardinSingle.event) := [b500,b501,b502,b503,b504,b505,b506,b507,b508,b509,b510,b511,b512,b513,b514,b515,b516,b517,b518,b519,b520,b521,b522,b523,b524,b525,b526,b527,b528,b529,b530,b531,b532,b533,b534,b535,b536,b537,b538,b539,b540,b541,b542,b543,b544,b545,b546,b547,b548,b549,b550,b551,b552,b553,b554,b555,b556,b557,b558,b559,b560,b561,b562,b563,b564,b565,b566,b567,b568,b569,b570,b571,b572,b573,b574,b575,b576,b577,b578,b579,b580,b581,b582,b583,b584,b585,b586,b587,b588,b589,b590,b591,b592,b593,b594,b595,b596,b597,b598,b599]
theorem hm5 : HardinMask.cover (g5.flatMap Bucket.ids) = 0x800000400000400000200000e000001800003c00003c0000000000000000040000020000000800000400000000000100000000000800000020000020000010000080000004000020000001800008800001800000600000700000f000000000002100001100000080000480000040000020000080000040000040000000000000000000000000100000000000000000000000000000000000000000000000001000001000008000000400000000000000000000000040000000000000000000000000000000000001000001800000000000600000700000b000000000002000002000000000000000000000000108000088000004000000000001042100000000400002400000200000100000400000420000000000100000000000000000000000000021084200000000000000000000000000000000000000000000000000000000004210800000000000000000000000000000000000001084210000000000000000002000003000003800003c00003800000000000000000040000000000020000000000000000000000001000000000000800000c00000000000300000382108780000000000000000080000008000024000000000008000000000006000003000001000007000000000000000000000000000000000000000000000000000000000000000000000840000000000000000008000010000008000000000000000000400000400000000000000000000000020000000000010000010000000000004000002000000000000000000200000000000840000000000020000020000000000008000004000010000000000000000000000001000001800001c00001e00001e00000e0000000000000000000000000000000421084000000210000000000000000000000000000000000004010840000003000001000001c0000000000070000078000078000038000000000000800000440000200000100000100000004000000000001000000000000000002000002104210000000800000000000010000000010842000000000001000000000000000000000000004210800000c00003800000000000084000000000042000000000000000000000002000000000001000001800000000000600000700210f0000000000002000000004200800000001080000421000000000210800 := by decide +kernel
theorem hl5 : (g5.flatMap Bucket.ids).length = 280 := by decide +kernel
end HardinVerified
namespace HardinVerified
open HistAudit
def b600 : Bucket HardinSingle.event := ⟨⟨5151863092,16,2,0⟩,[86,136],by decide +kernel⟩
def b601 : Bucket HardinSingle.event := ⟨⟨5151863110,2,0,0⟩,[3000,3075],by decide +kernel⟩
def b602 : Bucket HardinSingle.event := ⟨⟨5151863382,2,0,0⟩,[2876,2926],by decide +kernel⟩
def b603 : Bucket HardinSingle.event := ⟨⟨5151863638,1,0,0⟩,[4901],by decide +kernel⟩
def b604 : Bucket HardinSingle.event := ⟨⟨5151867190,2,0,0⟩,[4300,4375],by decide +kernel⟩
def b605 : Bucket HardinSingle.event := ⟨⟨5151932741,3,0,0⟩,[681,781,881],by decide +kernel⟩
def b606 : Bucket HardinSingle.event := ⟨⟨5151932758,5,0,0⟩,[4026,4126,4226,4451,4501],by decide +kernel⟩
def b607 : Bucket HardinSingle.event := ⟨⟨5151936838,5,0,0⟩,[2380,2530,2655,3005,3080],by decide +kernel⟩
def b608 : Bucket HardinSingle.event := ⟨⟨5152981573,3,0,0⟩,[1031,1106,1206],by decide +kernel⟩
def b609 : Bucket HardinSingle.event := ⟨⟨5152981846,6,0,0⟩,[5526,5576,5651,5726,6351,6401],by decide +kernel⟩
def b610 : Bucket HardinSingle.event := ⟨⟨5153051222,7,0,0⟩,[2106,2206,2306,2506,2881,2931,3306],by decide +kernel⟩
def b611 : Bucket HardinSingle.event := ⟨⟨5154100054,7,0,0⟩,[4656,4706,4731,4806,4906,5881,5931],by decide +kernel⟩
def b612 : Bucket HardinSingle.event := ⟨⟨5167452161,1,0,0⟩,[1020],by decide +kernel⟩
def b613 : Bucket HardinSingle.event := ⟨⟨5167456275,1,0,0⟩,[570],by decide +kernel⟩
def b614 : Bucket HardinSingle.event := ⟨⟨5168570369,1,0,0⟩,[945],by decide +kernel⟩
def b615 : Bucket HardinSingle.event := ⟨⟨5168570659,1,0,0⟩,[995],by decide +kernel⟩
def b616 : Bucket HardinSingle.event := ⟨⟨5168644114,1,0,0⟩,[1015],by decide +kernel⟩
def b617 : Bucket HardinSingle.event := ⟨⟨5168644115,2,0,0⟩,[415,565],by decide +kernel⟩
def b618 : Bucket HardinSingle.event := ⟨⟨5168644387,2,0,0⟩,[940,990],by decide +kernel⟩
def b619 : Bucket HardinSingle.event := ⟨⟨5168644388,1,0,0⟩,[265],by decide +kernel⟩
def b620 : Bucket HardinSingle.event := ⟨⟨5168644405,46,6,0⟩,[260,410,560,935,985,1010],by decide +kernel⟩
def b621 : Bucket HardinSingle.event := ⟨⟨5168648502,5,0,0⟩,[3455,3605,3755,4305,4380],by decide +kernel⟩
def b622 : Bucket HardinSingle.event := ⟨⟨5168714054,7,0,0⟩,[5080,5230,5380,5430,5480,5505,5705],by decide +kernel⟩
def b623 : Bucket HardinSingle.event := ⟨⟨5169762886,7,0,0⟩,[6080,6230,6280,6380,6430,6630,6705],by decide +kernel⟩
def b624 : Bucket HardinSingle.event := ⟨⟨5184233473,1,0,0⟩,[2095],by decide +kernel⟩
def b625 : Bucket HardinSingle.event := ⟨⟨5184233491,1,0,0⟩,[2870],by decide +kernel⟩
def b626 : Bucket HardinSingle.event := ⟨⟨5184237571,1,0,0⟩,[4395],by decide +kernel⟩
def b627 : Bucket HardinSingle.event := ⟨⟨5184237588,1,0,0⟩,[3770],by decide +kernel⟩
def b628 : Bucket HardinSingle.event := ⟨⟨5185351681,1,0,0⟩,[1470],by decide +kernel⟩
def b629 : Bucket HardinSingle.event := ⟨⟨5185351971,1,0,0⟩,[4745],by decide +kernel⟩
def b630 : Bucket HardinSingle.event := ⟨⟨5185351972,1,0,0⟩,[1695],by decide +kernel⟩
def b631 : Bucket HardinSingle.event := ⟨⟨5185355779,1,0,0⟩,[4320],by decide +kernel⟩
def b632 : Bucket HardinSingle.event := ⟨⟨5185421330,1,0,0⟩,[5070],by decide +kernel⟩
def b633 : Bucket HardinSingle.event := ⟨⟨5185421603,2,0,0⟩,[4670,4920],by decide +kernel⟩
def b634 : Bucket HardinSingle.event := ⟨⟨5185421620,2,0,0⟩,[4820,5470],by decide +kernel⟩
def b635 : Bucket HardinSingle.event := ⟨⟨5185425427,2,0,0⟩,[2090,2865],by decide +kernel⟩
def b636 : Bucket HardinSingle.event := ⟨⟨5185425428,4,0,0⟩,[2265,3615,3765,4390],by decide +kernel⟩
def b637 : Bucket HardinSingle.event := ⟨⟨5185425700,3,0,0⟩,[1465,1690,4740],by decide +kernel⟩
def b638 : Bucket HardinSingle.event := ⟨⟨5185425701,2,0,0⟩,[3465,4315],by decide +kernel⟩
def b639 : Bucket HardinSingle.event := ⟨⟨5185425717,5,0,0⟩,[4665,4815,4915,5065,5465],by decide +kernel⟩
def b640 : Bucket HardinSingle.event := ⟨⟨5185425718,108,16,0⟩,[1460,1685,2085,2260,2860,3460,3610,3760,4310,4385,4660,4735,4810,4910,5060,5460],by decide +kernel⟩
def b641 : Bucket HardinSingle.event := ⟨⟨5435957266,1,0,0⟩,[796],by decide +kernel⟩
def b642 : Bucket HardinSingle.event := ⟨⟨5435957283,1,0,0⟩,[896],by decide +kernel⟩
def b643 : Bucket HardinSingle.event := ⟨⟨5437075474,1,0,0⟩,[696],by decide +kernel⟩
def b644 : Bucket HardinSingle.event := ⟨⟨5437075747,2,0,0⟩,[396,546],by decide +kernel⟩
def b645 : Bucket HardinSingle.event := ⟨⟨5437145123,2,0,0⟩,[791,891],by decide +kernel⟩
def b646 : Bucket HardinSingle.event := ⟨⟨5437145396,3,0,0⟩,[391,541,691],by decide +kernel⟩
def b647 : Bucket HardinSingle.event := ⟨⟨5437145413,33,5,0⟩,[386,536,686,786,886],by decide +kernel⟩
def b648 : Bucket HardinSingle.event := ⟨⟨5437215062,7,0,0⟩,[3581,3731,4031,4131,4231,4456,4506],by decide +kernel⟩
def b649 : Bucket HardinSingle.event := ⟨⟨5438263894,4,0,0⟩,[5206,5356,5606,6206],by decide +kernel⟩
def b650 : Bucket HardinSingle.event := ⟨⟨5452734482,1,0,0⟩,[5520],by decide +kernel⟩
def b651 : Bucket HardinSingle.event := ⟨⟨5452734499,1,0,0⟩,[5720],by decide +kernel⟩
def b652 : Bucket HardinSingle.event := ⟨⟨5452738579,2,0,0⟩,[2545,3095],by decide +kernel⟩
def b653 : Bucket HardinSingle.event := ⟨⟨5452738596,2,0,0⟩,[2670,5395],by decide +kernel⟩
def b654 : Bucket HardinSingle.event := ⟨⟨5453852690,1,0,0⟩,[5445],by decide +kernel⟩
def b655 : Bucket HardinSingle.event := ⟨⟨5453852963,2,0,0⟩,[4795,4970],by decide +kernel⟩
def b656 : Bucket HardinSingle.event := ⟨⟨5453852980,2,0,0⟩,[4845,5495],by decide +kernel⟩
def b657 : Bucket HardinSingle.event := ⟨⟨5453856787,2,0,0⟩,[2395,3020],by decide +kernel⟩
def b658 : Bucket HardinSingle.event := ⟨⟨5453857060,2,0,0⟩,[1570,1770],by decide +kernel⟩
def b659 : Bucket HardinSingle.event := ⟨⟨5453926435,2,0,0⟩,[5515,5715],by decide +kernel⟩
def b660 : Bucket HardinSingle.event := ⟨⟨5453926436,5,0,0⟩,[2540,2665,3090,5240,5390],by decide +kernel⟩
def b661 : Bucket HardinSingle.event := ⟨⟨5453926708,5,0,0⟩,[4790,4840,4965,5440,5490],by decide +kernel⟩
def b662 : Bucket HardinSingle.event := ⟨⟨5453926709,7,0,0⟩,[1565,1765,2390,3015,4690,4940,5090],by decide +kernel⟩
def b663i0 : List ℕ := [1560,1760,2385,2535,2660,3010,3085,4685,4785,4835,4935,4960,5085,5235,5385,5435,5485,5510]
theorem b663h0 : collect HardinSingle.event 5453926726 b663i0=some (117,18,0) := by decide +kernel
def b663i1 : List ℕ := [5710]
theorem b663h1 : collect HardinSingle.event 5453926726 b663i1=some (6,1,0) := by decide +kernel
def b663 : Bucket HardinSingle.event := ⟨⟨5453926726,123,19,0⟩,b663i0++b663i1,(collect_append b663i0 (b663i1) b663h0 b663h1)⟩
def b664 : Bucket HardinSingle.event := ⟨⟨5721239587,2,0,0⟩,[4146,4521],by decide +kernel⟩
def b665 : Bucket HardinSingle.event := ⟨⟨5721239604,1,0,0⟩,[4246],by decide +kernel⟩
def b666 : Bucket HardinSingle.event := ⟨⟨5722357795,2,0,0⟩,[4046,4471],by decide +kernel⟩
def b667 : Bucket HardinSingle.event := ⟨⟨5722358068,5,0,0⟩,[2246,2346,2971,3596,3746],by decide +kernel⟩
def b668 : Bucket HardinSingle.event := ⟨⟨5722427444,3,0,0⟩,[4141,4241,4516],by decide +kernel⟩
def b669 : Bucket HardinSingle.event := ⟨⟨5722427717,7,0,0⟩,[2241,2341,2966,3591,3741,4041,4466],by decide +kernel⟩
def b670 : Bucket HardinSingle.event := ⟨⟨5722427734,54,10,0⟩,[2236,2336,2961,3586,3736,4036,4136,4236,4461,4511],by decide +kernel⟩
def b671 : Bucket HardinSingle.event := ⟨⟨8590983169,1,0,0⟩,[49],by decide +kernel⟩
def b672 : Bucket HardinSingle.event := ⟨⟨8592032001,1,0,0⟩,[44],by decide +kernel⟩
def b673 : Bucket HardinSingle.event := ⟨⟨8592032257,8,1,0⟩,[39],by decide +kernel⟩
def b674 : Bucket HardinSingle.event := ⟨⟨8592032785,1,0,0⟩,[579],by decide +kernel⟩
def b675 : Bucket HardinSingle.event := ⟨⟨8592033058,1,0,0⟩,[1804],by decide +kernel⟩
def b676 : Bucket HardinSingle.event := ⟨⟨8593081089,1,0,0⟩,[159],by decide +kernel⟩
def b677 : Bucket HardinSingle.event := ⟨⟨8593081345,2,0,0⟩,[804,904],by decide +kernel⟩
def b678 : Bucket HardinSingle.event := ⟨⟨8593081617,2,0,0⟩,[2554,2679],by decide +kernel⟩
def b679 : Bucket HardinSingle.event := ⟨⟨8593146913,1,0,0⟩,[854],by decide +kernel⟩
def b680 : Bucket HardinSingle.event := ⟨⟨8593147186,1,0,0⟩,[2604],by decide +kernel⟩
def b681 : Bucket HardinSingle.event := ⟨⟨8594195473,2,0,0⟩,[434,584],by decide +kernel⟩
def b682 : Bucket HardinSingle.event := ⟨⟨8594195729,2,0,0⟩,[5254,5404],by decide +kernel⟩
def b683 : Bucket HardinSingle.event := ⟨⟨8594199843,1,0,0⟩,[3979],by decide +kernel⟩
def b684 : Bucket HardinSingle.event := ⟨⟨8594265122,1,0,0⟩,[484],by decide +kernel⟩
def b685 : Bucket HardinSingle.event := ⟨⟨8594265394,1,0,0⟩,[5304],by decide +kernel⟩
def b686 : Bucket HardinSingle.event := ⟨⟨8594265395,1,0,0⟩,[3679],by decide +kernel⟩
def b687 : Bucket HardinSingle.event := ⟨⟨8595313954,2,0,0⟩,[1609,1809],by decide +kernel⟩
def b688 : Bucket HardinSingle.event := ⟨⟨8595318051,1,0,0⟩,[2059],by decide +kernel⟩
def b689 : Bucket HardinSingle.event := ⟨⟨8595383603,1,0,0⟩,[1659],by decide +kernel⟩
def b690 : Bucket HardinSingle.event := ⟨⟨8858370049,1,0,0⟩,[24],by decide +kernel⟩
def b691 : Bucket HardinSingle.event := ⟨⟨8860532737,1,0,0⟩,[19],by decide +kernel⟩
def b692 : Bucket HardinSingle.event := ⟨⟨8860533265,9,1,0⟩,[14],by decide +kernel⟩
def b693 : Bucket HardinSingle.event := ⟨⟨8860533793,1,0,0⟩,[504],by decide +kernel⟩
def b694 : Bucket HardinSingle.event := ⟨⟨8860533810,1,0,0⟩,[554],by decide +kernel⟩
def b695 : Bucket HardinSingle.event := ⟨⟨8860534066,1,0,0⟩,[1729],by decide +kernel⟩
def b696 : Bucket HardinSingle.event := ⟨⟨8860534083,1,0,0⟩,[1779],by decide +kernel⟩
def b697 : Bucket HardinSingle.event := ⟨⟨8861582097,1,0,0⟩,[184],by decide +kernel⟩
def b698 : Bucket HardinSingle.event := ⟨⟨8861582353,2,0,0⟩,[1079,1129],by decide +kernel⟩
def b699 : Bucket HardinSingle.event := ⟨⟨8861582625,2,0,0⟩,[2479,2629],by decide +kernel⟩
def g6 : List (Bucket HardinSingle.event) := [b600,b601,b602,b603,b604,b605,b606,b607,b608,b609,b610,b611,b612,b613,b614,b615,b616,b617,b618,b619,b620,b621,b622,b623,b624,b625,b626,b627,b628,b629,b630,b631,b632,b633,b634,b635,b636,b637,b638,b639,b640,b641,b642,b643,b644,b645,b646,b647,b648,b649,b650,b651,b652,b653,b654,b655,b656,b657,b658,b659,b660,b661,b662,b663,b664,b665,b666,b667,b668,b669,b670,b671,b672,b673,b674,b675,b676,b677,b678,b679,b680,b681,b682,b683,b684,b685,b686,b687,b688,b689,b690,b691,b692,b693,b694,b695,b696,b697,b698,b699]
theorem hm6 : HardinMask.cover (g6.flatMap Bucket.ids) = 0x200000000000000000040000000000000000000000000000000000000000000000000400000020000100000008000000000000000010000000000004000004000000000000000000000000000000100000000000000000000000000000000000008000000000002000000000000000000000000000000000000004108420000000000000800000000004000000100000000000041084200842100421000210840000010084210000010000000000001000000000000400108400000400000000000000000000000000004210042100000000000000000000004210000108001084420000000000000210800108440084200000000021088000004000420004211000000000000000000000000000000000210842000000084210800000000000008421080000000000001084210000000000000421084000000000000000000042108400000000000000000004210840000000000080000000000000000000000000000000000000000000000000004210804210800000000000080000000000000008420108420000000000000000000000000000210800000000000000000000000000000000000040000000000000000000000000000000000000000000000000000842108000000000000108421000000084200000008400000000002104210000000000000000000000000000000000000000000008042108000002000001000000000000402108400000400000080000000000000000000084210000000042100000004000000000210004210000000400000000000000000000000040084200000080000000000000000000000000000000000000000000000000000000000000210000008042100000002000000008420000008000000000002000000000421000000000000000000000042100000000000000000000000000000000000000000000000000000000000000040000000000000000002000004000000800000000000801084000842000000000210800000010108420000004000000000001010842000000000000000000001084200000000000000000000000108042104042100000001000010000000000004000084001084000000000000000000000000000002100000000000000000010000008000010000000000004000000002108001084000 := by decide +kernel
theorem hl6 : (g6.flatMap Bucket.ids).length = 270 := by decide +kernel
end HardinVerified
namespace HardinVerified
open HistAudit
def b700 : Bucket HardinSingle.event := ⟨⟨8861647649,1,0,0⟩,[134],by decide +kernel⟩
def b701 : Bucket HardinSingle.event := ⟨⟨8861647921,2,0,0⟩,[779,879],by decide +kernel⟩
def b702 : Bucket HardinSingle.event := ⟨⟨8861648177,1,0,0⟩,[2304],by decide +kernel⟩
def b703 : Bucket HardinSingle.event := ⟨⟨8861648194,2,0,0⟩,[2529,2654],by decide +kernel⟩
def b704 : Bucket HardinSingle.event := ⟨⟨8861648195,1,0,0⟩,[2804],by decide +kernel⟩
def b705 : Bucket HardinSingle.event := ⟨⟨8861652019,1,0,0⟩,[829],by decide +kernel⟩
def b706 : Bucket HardinSingle.event := ⟨⟨8861652291,1,0,0⟩,[2254],by decide +kernel⟩
def b707 : Bucket HardinSingle.event := ⟨⟨8861652292,1,0,0⟩,[2579],by decide +kernel⟩
def b708 : Bucket HardinSingle.event := ⟨⟨8862696481,2,0,0⟩,[359,509],by decide +kernel⟩
def b709 : Bucket HardinSingle.event := ⟨⟨8862696737,2,0,0⟩,[5179,5329],by decide +kernel⟩
def b710 : Bucket HardinSingle.event := ⟨⟨8862700851,1,0,0⟩,[3929],by decide +kernel⟩
def b711 : Bucket HardinSingle.event := ⟨⟨8862766130,2,0,0⟩,[409,559],by decide +kernel⟩
def b712 : Bucket HardinSingle.event := ⟨⟨8862766402,2,0,0⟩,[5229,5379],by decide +kernel⟩
def b713 : Bucket HardinSingle.event := ⟨⟨8862766403,3,0,0⟩,[3604,3754,3954],by decide +kernel⟩
def b714 : Bucket HardinSingle.event := ⟨⟨8862770227,1,0,0⟩,[459],by decide +kernel⟩
def b715 : Bucket HardinSingle.event := ⟨⟨8862770500,2,0,0⟩,[3654,5279],by decide +kernel⟩
def b716 : Bucket HardinSingle.event := ⟨⟨8863814962,2,0,0⟩,[1534,1734],by decide +kernel⟩
def b717 : Bucket HardinSingle.event := ⟨⟨8863819059,1,0,0⟩,[2009],by decide +kernel⟩
def b718 : Bucket HardinSingle.event := ⟨⟨8863884611,3,0,0⟩,[1584,1784,2034],by decide +kernel⟩
def b719 : Bucket HardinSingle.event := ⟨⟨8863888708,1,0,0⟩,[1634],by decide +kernel⟩
def b720 : Bucket HardinSingle.event := ⟨⟨8879481891,1,0,0⟩,[634],by decide +kernel⟩
def b721 : Bucket HardinSingle.event := ⟨⟨8879482147,1,0,0⟩,[6179],by decide +kernel⟩
def b722 : Bucket HardinSingle.event := ⟨⟨8879482164,1,0,0⟩,[3904],by decide +kernel⟩
def b723 : Bucket HardinSingle.event := ⟨⟨8880596275,2,0,0⟩,[1484,3209],by decide +kernel⟩
def b724 : Bucket HardinSingle.event := ⟨⟨8880600372,2,0,0⟩,[1959,1984],by decide +kernel⟩
def b725 : Bucket HardinSingle.event := ⟨⟨9127919617,1,0,0⟩,[48],by decide +kernel⟩
def b726 : Bucket HardinSingle.event := ⟨⟨9129034001,1,0,0⟩,[43],by decide +kernel⟩
def b727 : Bucket HardinSingle.event := ⟨⟨9129034273,8,1,0⟩,[38],by decide +kernel⟩
def b728 : Bucket HardinSingle.event := ⟨⟨9129034801,1,0,0⟩,[529],by decide +kernel⟩
def b729 : Bucket HardinSingle.event := ⟨⟨9129034818,1,0,0⟩,[578],by decide +kernel⟩
def b730 : Bucket HardinSingle.event := ⟨⟨9129035074,1,0,0⟩,[1754],by decide +kernel⟩
def b731 : Bucket HardinSingle.event := ⟨⟨9129035091,1,0,0⟩,[1803],by decide +kernel⟩
def b732 : Bucket HardinSingle.event := ⟨⟨9130083361,1,0,0⟩,[1104],by decide +kernel⟩
def b733 : Bucket HardinSingle.event := ⟨⟨9130083633,1,0,0⟩,[2504],by decide +kernel⟩
def b734 : Bucket HardinSingle.event := ⟨⟨9130148657,1,0,0⟩,[158],by decide +kernel⟩
def b735 : Bucket HardinSingle.event := ⟨⟨9130148929,2,0,0⟩,[803,903],by decide +kernel⟩
def b736 : Bucket HardinSingle.event := ⟨⟨9130149185,2,0,0⟩,[2229,2329],by decide +kernel⟩
def b737 : Bucket HardinSingle.event := ⟨⟨9130149202,2,0,0⟩,[2553,2678],by decide +kernel⟩
def b738 : Bucket HardinSingle.event := ⟨⟨9130149203,1,0,0⟩,[2828],by decide +kernel⟩
def b739 : Bucket HardinSingle.event := ⟨⟨9130153027,1,0,0⟩,[853],by decide +kernel⟩
def b740 : Bucket HardinSingle.event := ⟨⟨9130153299,1,0,0⟩,[2278],by decide +kernel⟩
def b741 : Bucket HardinSingle.event := ⟨⟨9130153300,1,0,0⟩,[2603],by decide +kernel⟩
def b742 : Bucket HardinSingle.event := ⟨⟨9131197489,2,0,0⟩,[384,534],by decide +kernel⟩
def b743 : Bucket HardinSingle.event := ⟨⟨9131197745,2,0,0⟩,[5204,5354],by decide +kernel⟩
def b744 : Bucket HardinSingle.event := ⟨⟨9131267138,2,0,0⟩,[433,583],by decide +kernel⟩
def b745 : Bucket HardinSingle.event := ⟨⟨9131267410,2,0,0⟩,[5253,5403],by decide +kernel⟩
def b746 : Bucket HardinSingle.event := ⟨⟨9131267411,3,0,0⟩,[3628,3778,3978],by decide +kernel⟩
def b747 : Bucket HardinSingle.event := ⟨⟨9131271235,1,0,0⟩,[483],by decide +kernel⟩
def b748 : Bucket HardinSingle.event := ⟨⟨9131271508,2,0,0⟩,[3678,5303],by decide +kernel⟩
def b749 : Bucket HardinSingle.event := ⟨⟨9132315970,2,0,0⟩,[1559,1759],by decide +kernel⟩
def b750 : Bucket HardinSingle.event := ⟨⟨9132385619,3,0,0⟩,[1608,1808,2058],by decide +kernel⟩
def b751 : Bucket HardinSingle.event := ⟨⟨9132389716,1,0,0⟩,[1658],by decide +kernel⟩
def b752 : Bucket HardinSingle.event := ⟨⟨9143582721,1,0,0⟩,[23],by decide +kernel⟩
def b753 : Bucket HardinSingle.event := ⟨⟨9145815041,1,0,0⟩,[18],by decide +kernel⟩
def b754 : Bucket HardinSingle.event := ⟨⟨9145815586,9,1,0⟩,[13],by decide +kernel⟩
def b755 : Bucket HardinSingle.event := ⟨⟨9145816114,1,0,0⟩,[979],by decide +kernel⟩
def b756 : Bucket HardinSingle.event := ⟨⟨9145816131,1,0,0⟩,[503],by decide +kernel⟩
def b757 : Bucket HardinSingle.event := ⟨⟨9145816132,1,0,0⟩,[553],by decide +kernel⟩
def b758 : Bucket HardinSingle.event := ⟨⟨9145816387,1,0,0⟩,[1679],by decide +kernel⟩
def b759 : Bucket HardinSingle.event := ⟨⟨9145816404,1,0,0⟩,[1728],by decide +kernel⟩
def b760 : Bucket HardinSingle.event := ⟨⟨9145816405,1,0,0⟩,[1778],by decide +kernel⟩
def b761 : Bucket HardinSingle.event := ⟨⟨9146864674,1,0,0⟩,[1229],by decide +kernel⟩
def b762 : Bucket HardinSingle.event := ⟨⟨9146864946,1,0,0⟩,[4854],by decide +kernel⟩
def b763 : Bucket HardinSingle.event := ⟨⟨9146929970,1,0,0⟩,[183],by decide +kernel⟩
def b764 : Bucket HardinSingle.event := ⟨⟨9146930242,2,0,0⟩,[1078,1128],by decide +kernel⟩
def b765 : Bucket HardinSingle.event := ⟨⟨9146930498,2,0,0⟩,[4779,4829],by decide +kernel⟩
def b766 : Bucket HardinSingle.event := ⟨⟨9146930515,2,0,0⟩,[2478,2628],by decide +kernel⟩
def b767 : Bucket HardinSingle.event := ⟨⟨9146930516,1,0,0⟩,[2778],by decide +kernel⟩
def b768 : Bucket HardinSingle.event := ⟨⟨9146934067,1,0,0⟩,[133],by decide +kernel⟩
def b769 : Bucket HardinSingle.event := ⟨⟨9146934340,3,0,0⟩,[778,828,878],by decide +kernel⟩
def b770 : Bucket HardinSingle.event := ⟨⟨9146934595,1,0,0⟩,[4729],by decide +kernel⟩
def b771 : Bucket HardinSingle.event := ⟨⟨9146934612,2,0,0⟩,[2203,2303],by decide +kernel⟩
def b772 : Bucket HardinSingle.event := ⟨⟨9146934613,5,0,0⟩,[2253,2528,2578,2653,2803],by decide +kernel⟩
def b773 : Bucket HardinSingle.event := ⟨⟨9147978802,2,0,0⟩,[934,984],by decide +kernel⟩
def b774 : Bucket HardinSingle.event := ⟨⟨9147979058,2,0,0⟩,[6229,6279],by decide +kernel⟩
def b775 : Bucket HardinSingle.event := ⟨⟨9147983155,1,0,0⟩,[6154],by decide +kernel⟩
def b776 : Bucket HardinSingle.event := ⟨⟨9148048451,3,0,0⟩,[358,508,633],by decide +kernel⟩
def b777 : Bucket HardinSingle.event := ⟨⟨9148048723,3,0,0⟩,[5178,5328,6178],by decide +kernel⟩
def b778 : Bucket HardinSingle.event := ⟨⟨9148048724,4,0,0⟩,[3553,3703,3903,3928],by decide +kernel⟩
def b779 : Bucket HardinSingle.event := ⟨⟨9148052548,3,0,0⟩,[408,458,558],by decide +kernel⟩
def b780 : Bucket HardinSingle.event := ⟨⟨9148052821,7,0,0⟩,[3603,3653,3753,3953,5228,5278,5378],by decide +kernel⟩
def b781 : Bucket HardinSingle.event := ⟨⟨9149097283,3,0,0⟩,[1459,1684,3184],by decide +kernel⟩
def b782 : Bucket HardinSingle.event := ⟨⟨9149166932,7,0,0⟩,[1483,1533,1733,1958,1983,2008,3208],by decide +kernel⟩
def b783 : Bucket HardinSingle.event := ⟨⟨9149171029,4,0,0⟩,[1583,1633,1783,2033],by decide +kernel⟩
def b784 : Bucket HardinSingle.event := ⟨⟨9160359937,8,1,0⟩,[22],by decide +kernel⟩
def b785 : Bucket HardinSingle.event := ⟨⟨9161478145,9,1,0⟩,[47],by decide +kernel⟩
def b786 : Bucket HardinSingle.event := ⟨⟨9162596353,8,1,0⟩,[17],by decide +kernel⟩
def b787 : Bucket HardinSingle.event := ⟨⟨9162596626,9,1,0⟩,[42],by decide +kernel⟩
def b788 : Bucket HardinSingle.event := ⟨⟨9162596899,144,34,2⟩,[12,37],by decide +kernel⟩
def b789 : Bucket HardinSingle.event := ⟨⟨9162597189,2,0,0⟩,[551,576],by decide +kernel⟩
def b790 : Bucket HardinSingle.event := ⟨⟨9162597190,2,0,0⟩,[1775,1800],by decide +kernel⟩
def b791 : Bucket HardinSingle.event := ⟨⟨9162597444,2,0,0⟩,[528,978],by decide +kernel⟩
def b792 : Bucket HardinSingle.event := ⟨⟨9162597445,38,5,0⟩,[502,527,552,577,977],by decide +kernel⟩
def b793 : Bucket HardinSingle.event := ⟨⟨9162597462,4,0,0⟩,[1726,1751,1776,1801],by decide +kernel⟩
def b794 : Bucket HardinSingle.event := ⟨⟨9162597700,2,0,0⟩,[1704,4604],by decide +kernel⟩
def b795 : Bucket HardinSingle.event := ⟨⟨9162597717,4,0,0⟩,[1678,1703,1753,4603],by decide +kernel⟩
def b796 : Bucket HardinSingle.event := ⟨⟨9162597718,47,7,0⟩,[1677,1702,1727,1752,1777,1802,4602],by decide +kernel⟩
def b797 : Bucket HardinSingle.event := ⟨⟨9162666565,2,0,0⟩,[826,851],by decide +kernel⟩
def b798 : Bucket HardinSingle.event := ⟨⟨9162666566,2,0,0⟩,[2575,2600],by decide +kernel⟩
def b799 : Bucket HardinSingle.event := ⟨⟨9162666838,2,0,0⟩,[2251,2276],by decide +kernel⟩
def g7 : List (Bucket HardinSingle.event) := [b700,b701,b702,b703,b704,b705,b706,b707,b708,b709,b710,b711,b712,b713,b714,b715,b716,b717,b718,b719,b720,b721,b722,b723,b724,b725,b726,b727,b728,b729,b730,b731,b732,b733,b734,b735,b736,b737,b738,b739,b740,b741,b742,b743,b744,b745,b746,b747,b748,b749,b750,b751,b752,b753,b754,b755,b756,b757,b758,b759,b760,b761,b762,b763,b764,b765,b766,b767,b768,b769,b770,b771,b772,b773,b774,b775,b776,b777,b778,b779,b780,b781,b782,b783,b784,b785,b786,b787,b788,b789,b790,b791,b792,b793,b794,b795,b796,b797,b798,b799]
theorem hm7 : HardinMask.cover (g7.flatMap Bucket.ids) = 0x8000000000002000000000000c0000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000c000004000003000000800000c000002000003000001000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000400000200000000000080000000000020000000000000000000000000000001c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000060000030000018000000000000000000000000000000400000600000000000080000040000060000010000018000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000180000040000000000000000000000004000006000001000000900000c8000020000030000010000004000000000000000000000000000000000000200000180000050000068000020000008000000000000000000000000000000000004000006000003000001800000c00000000000000000000000000000000000010f000187800087800061c00001c00010e000040000060000010000018000008000006000000000001800000800000000000000000000000000000000000000000000000000000000200000000000000000000000010000010000004000000000000000000000010e000000000040000000800000c000002800003400000800000c000000000000000000000000000000000006000000000000870000c3800043800030c0000800000c000002000003000001000000c000000000000000000000000000000000000000000080000040000060000000000000000000018c6000c63000 := by decide +kernel
theorem hl7 : (g7.flatMap Bucket.ids).length = 189 := by decide +kernel
end HardinVerified
namespace HardinVerified
open HistAudit
def b800 : Bucket HardinSingle.event := ⟨⟨9162670645,2,0,0⟩,[455,480],by decide +kernel⟩
def b801 : Bucket HardinSingle.event := ⟨⟨9162670646,2,0,0⟩,[3650,3675],by decide +kernel⟩
def b802 : Bucket HardinSingle.event := ⟨⟨9163711555,2,0,0⟩,[1103,1228],by decide +kernel⟩
def b803 : Bucket HardinSingle.event := ⟨⟨9163711811,2,0,0⟩,[4804,5979],by decide +kernel⟩
def b804 : Bucket HardinSingle.event := ⟨⟨9163711828,2,0,0⟩,[2503,4853],by decide +kernel⟩
def b805 : Bucket HardinSingle.event := ⟨⟨9163715380,25,3,0⟩,[132,157,182],by decide +kernel⟩
def b806 : Bucket HardinSingle.event := ⟨⟨9163715398,2,0,0⟩,[2800,2825],by decide +kernel⟩
def b807 : Bucket HardinSingle.event := ⟨⟨9163715653,80,10,0⟩,[777,802,827,852,877,902,1077,1102,1127,1227],by decide +kernel⟩
def b808 : Bucket HardinSingle.event := ⟨⟨9163715670,9,0,0⟩,[2526,2551,2576,2601,2651,2676,2776,2801,2826],by decide +kernel⟩
def b809 : Bucket HardinSingle.event := ⟨⟨9163715908,2,0,0⟩,[4754,5954],by decide +kernel⟩
def b810 : Bucket HardinSingle.event := ⟨⟨9163715925,9,0,0⟩,[2228,2328,4728,4753,4778,4803,4828,5953,5978],by decide +kernel⟩
def b811i0 : List ℕ := [2202,2227,2252,2277,2302,2327,2477,2502,2527,2552,2577,2602,2627,2652,2677,2777,2802,2827]
theorem b811h0 : collect HardinSingle.event 9163715926 b811i0=some (134,18,0) := by decide +kernel
def b811i1 : List ℕ := [4727,4752,4777,4802,4827,4852,5952,5977]
theorem b811h1 : collect HardinSingle.event 9163715926 b811i1=some (54,8,0) := by decide +kernel
def b811 : Bucket HardinSingle.event := ⟨⟨9163715926,188,26,0⟩,b811i0++b811i1,(collect_append b811i0 (b811i1) b811h0 b811h1)⟩
def b812 : Bucket HardinSingle.event := ⟨⟨9163719478,2,0,0⟩,[3950,3975],by decide +kernel⟩
def b813 : Bucket HardinSingle.event := ⟨⟨9163785029,6,0,0⟩,[406,431,456,481,556,581],by decide +kernel⟩
def b814 : Bucket HardinSingle.event := ⟨⟨9163785046,9,0,0⟩,[3601,3626,3651,3676,3751,3776,3926,3951,3976],by decide +kernel⟩
def b815 : Bucket HardinSingle.event := ⟨⟨9163785302,6,0,0⟩,[5226,5251,5276,5301,5376,5401],by decide +kernel⟩
def b816 : Bucket HardinSingle.event := ⟨⟨9163789126,9,0,0⟩,[1580,1605,1630,1655,1780,1805,2005,2030,2055],by decide +kernel⟩
def b817 : Bucket HardinSingle.event := ⟨⟨9164760115,2,0,0⟩,[959,1159],by decide +kernel⟩
def b818 : Bucket HardinSingle.event := ⟨⟨9164760371,2,0,0⟩,[6254,6729],by decide +kernel⟩
def b819 : Bucket HardinSingle.event := ⟨⟨9164764468,2,0,0⟩,[6204,6704],by decide +kernel⟩
def b820 : Bucket HardinSingle.event := ⟨⟨9164829764,6,0,0⟩,[383,533,933,958,983,1158],by decide +kernel⟩
def b821 : Bucket HardinSingle.event := ⟨⟨9164830036,9,0,0⟩,[5203,5353,6153,6203,6228,6253,6278,6703,6728],by decide +kernel⟩
def b822 : Bucket HardinSingle.event := ⟨⟨9164830037,6,0,0⟩,[3578,3728,5428,5453,5478,6303],by decide +kernel⟩
def b823 : Bucket HardinSingle.event := ⟨⟨9164833861,109,15,0⟩,[357,382,407,432,457,482,507,532,557,582,632,932,957,982,1157],by decide +kernel⟩
def b824i0 : List ℕ := [3552,3577,3602,3627,3652,3677,3702,3727,3752,3777,3902,3927,3952,3977,5177,5202,5227,5252]
theorem b824h0 : collect HardinSingle.event 9164834134 b824i0=some (133,18,0) := by decide +kernel
def b824i1 : List ℕ := [5277,5302,5327,5352,5377,5402,5427,5452,5477,6152,6177,6202,6227,6252,6277,6302,6702,6727]
theorem b824h1 : collect HardinSingle.event 9164834134 b824i1=some (125,18,0) := by decide +kernel
def b824 : Bucket HardinSingle.event := ⟨⟨9164834134,258,36,0⟩,b824i0++b824i1,(collect_append b824i0 (b824i1) b824h0 b824h1)⟩
def b825 : Bucket HardinSingle.event := ⟨⟨9164903510,14,0,0⟩,[1531,1556,1581,1606,1631,1656,1731,1756,1781,1806,1981,2006,2031,2056],by decide +kernel⟩
def b826 : Bucket HardinSingle.event := ⟨⟨9165878596,9,0,0⟩,[1509,1709,3159,3234,4559,4584,4609,4984,5809],by decide +kernel⟩
def b827 : Bucket HardinSingle.event := ⟨⟨9165948245,14,0,0⟩,[1458,1508,1558,1683,1708,1758,3158,3183,3233,4558,4583,4608,4983,5808],by decide +kernel⟩
def b828i0 : List ℕ := [1457,1482,1507,1532,1557,1582,1607,1632,1657,1682,1707,1732,1757,1782,1807,1957,1982,2007]
theorem b828h0 : collect HardinSingle.event 9165952342 b828i0=some (118,18,0) := by decide +kernel
def b828i1 : List ℕ := [2032,2057,3157,3182,3207,3232,4557,4582,4607,4982,5807]
theorem b828h1 : collect HardinSingle.event 9165952342 b828i1=some (63,11,0) := by decide +kernel
def b828 : Bucket HardinSingle.event := ⟨⟨9165952342,181,29,0⟩,b828i0++b828i1,(collect_append b828i0 (b828i1) b828h0 b828h1)⟩
def b829 : Bucket HardinSingle.event := ⟨⟨9179382309,2,0,0⟩,[730,755],by decide +kernel⟩
def b830 : Bucket HardinSingle.event := ⟨⟨9179382310,2,0,0⟩,[4075,4100],by decide +kernel⟩
def b831 : Bucket HardinSingle.event := ⟨⟨9179451958,2,0,0⟩,[2155,2180],by decide +kernel⟩
def b832 : Bucket HardinSingle.event := ⟨⟨9180500790,3,0,0⟩,[3280,3330,3380],by decide +kernel⟩
def b833 : Bucket HardinSingle.event := ⟨⟨9193918465,1,0,0⟩,[745],by decide +kernel⟩
def b834 : Bucket HardinSingle.event := ⟨⟨9195036673,1,0,0⟩,[645],by decide +kernel⟩
def b835 : Bucket HardinSingle.event := ⟨⟨9195040770,1,0,0⟩,[770],by decide +kernel⟩
def b836 : Bucket HardinSingle.event := ⟨⟨9196154881,1,0,0⟩,[620],by decide +kernel⟩
def b837 : Bucket HardinSingle.event := ⟨⟨9196155154,1,0,0⟩,[1220],by decide +kernel⟩
def b838 : Bucket HardinSingle.event := ⟨⟨9196158978,1,0,0⟩,[740],by decide +kernel⟩
def b839 : Bucket HardinSingle.event := ⟨⟨9196159251,1,0,0⟩,[640],by decide +kernel⟩
def b840 : Bucket HardinSingle.event := ⟨⟨9196159252,1,0,0⟩,[765],by decide +kernel⟩
def b841 : Bucket HardinSingle.event := ⟨⟨9196159524,2,0,0⟩,[615,1215],by decide +kernel⟩
def b842 : Bucket HardinSingle.event := ⟨⟨9196159525,38,5,0⟩,[610,635,735,760,1210],by decide +kernel⟩
def b843 : Bucket HardinSingle.event := ⟨⟨9196163622,4,0,0⟩,[3830,3905,4080,4105],by decide +kernel⟩
def b844 : Bucket HardinSingle.event := ⟨⟨9197278006,4,0,0⟩,[6130,6180,6405,6680],by decide +kernel⟩
def b845 : Bucket HardinSingle.event := ⟨⟨9210699778,1,0,0⟩,[4095],by decide +kernel⟩
def b846 : Bucket HardinSingle.event := ⟨⟨9211817986,1,0,0⟩,[3920],by decide +kernel⟩
def b847 : Bucket HardinSingle.event := ⟨⟨9211822083,1,0,0⟩,[4120],by decide +kernel⟩
def b848 : Bucket HardinSingle.event := ⟨⟨9212936194,1,0,0⟩,[3845],by decide +kernel⟩
def b849 : Bucket HardinSingle.event := ⟨⟨9212936467,1,0,0⟩,[3320],by decide +kernel⟩
def b850 : Bucket HardinSingle.event := ⟨⟨9212936740,2,0,0⟩,[3245,6220],by decide +kernel⟩
def b851 : Bucket HardinSingle.event := ⟨⟨9212940291,1,0,0⟩,[4090],by decide +kernel⟩
def b852 : Bucket HardinSingle.event := ⟨⟨9212940564,1,0,0⟩,[3915],by decide +kernel⟩
def b853 : Bucket HardinSingle.event := ⟨⟨9212940565,1,0,0⟩,[4115],by decide +kernel⟩
def b854 : Bucket HardinSingle.event := ⟨⟨9212940837,4,0,0⟩,[3240,3315,3840,6215],by decide +kernel⟩
def b855 : Bucket HardinSingle.event := ⟨⟨9212940838,47,7,0⟩,[3235,3310,3835,3910,4085,4110,6210],by decide +kernel⟩
def b856 : Bucket HardinSingle.event := ⟨⟨9445572609,1,0,0⟩,[71],by decide +kernel⟩
def b857 : Bucket HardinSingle.event := ⟨⟨9446690817,1,0,0⟩,[196],by decide +kernel⟩
def b858 : Bucket HardinSingle.event := ⟨⟨9446760449,1,0,0⟩,[121],by decide +kernel⟩
def b859 : Bucket HardinSingle.event := ⟨⟨9447878657,1,0,0⟩,[66],by decide +kernel⟩
def b860 : Bucket HardinSingle.event := ⟨⟨9447878930,1,0,0⟩,[191],by decide +kernel⟩
def b861 : Bucket HardinSingle.event := ⟨⟨9447878947,1,0,0⟩,[116],by decide +kernel⟩
def b862 : Bucket HardinSingle.event := ⟨⟨9447879220,25,3,0⟩,[61,111,186],by decide +kernel⟩
def b863 : Bucket HardinSingle.event := ⟨⟨9447879238,2,0,0⟩,[2975,3025],by decide +kernel⟩
def b864 : Bucket HardinSingle.event := ⟨⟨9447879510,3,0,0⟩,[2851,2901,3051],by decide +kernel⟩
def b865 : Bucket HardinSingle.event := ⟨⟨9447879766,4,0,0⟩,[4876,4926,4951,6001],by decide +kernel⟩
def b866 : Bucket HardinSingle.event := ⟨⟨9447883318,2,0,0⟩,[4275,4325],by decide +kernel⟩
def b867 : Bucket HardinSingle.event := ⟨⟨9447948869,6,0,0⟩,[656,706,731,756,831,856],by decide +kernel⟩
def b868 : Bucket HardinSingle.event := ⟨⟨9447948886,9,0,0⟩,[4001,4051,4076,4101,4176,4201,4351,4426,4476],by decide +kernel⟩
def b869 : Bucket HardinSingle.event := ⟨⟨9447952966,9,0,0⟩,[2355,2405,2430,2455,2580,2605,2780,2980,3030],by decide +kernel⟩
def b870 : Bucket HardinSingle.event := ⟨⟨9448997701,7,0,0⟩,[1006,1056,1081,1131,1181,1231,1256],by decide +kernel⟩
def b871 : Bucket HardinSingle.event := ⟨⟨9448997974,14,0,0⟩,[5501,5551,5626,5676,5701,5751,5776,6326,6376,6426,6451,6476,6751,6776],by decide +kernel⟩
def b872 : Bucket HardinSingle.event := ⟨⟨9449067350,16,0,0⟩,[2081,2131,2156,2181,2256,2281,2481,2631,2856,2906,3056,3256,3281,3331,3356,3381],by decide +kernel⟩
def b873 : Bucket HardinSingle.event := ⟨⟨9450116182,17,0,0⟩,[4631,4681,4781,4831,4856,4881,4931,4956,5006,5831,5856,5906,5956,5981,6006,6506,6531],by decide +kernel⟩
def b874 : Bucket HardinSingle.event := ⟨⟨9462349825,2,0,0⟩,[220,320],by decide +kernel⟩
def b875 : Bucket HardinSingle.event := ⟨⟨9462423553,1,0,0⟩,[470],by decide +kernel⟩
def b876 : Bucket HardinSingle.event := ⟨⟨9463468033,2,0,0⟩,[1195,1270],by decide +kernel⟩
def b877 : Bucket HardinSingle.event := ⟨⟨9463541761,2,0,0⟩,[295,345],by decide +kernel⟩
def b878 : Bucket HardinSingle.event := ⟨⟨9463541779,1,0,0⟩,[495],by decide +kernel⟩
def b879 : Bucket HardinSingle.event := ⟨⟨9464586241,1,0,0⟩,[1170],by decide +kernel⟩
def b880 : Bucket HardinSingle.event := ⟨⟨9464586514,1,0,0⟩,[1245],by decide +kernel⟩
def b881 : Bucket HardinSingle.event := ⟨⟨9464659969,2,0,0⟩,[215,315],by decide +kernel⟩
def g8 : List (Bucket HardinSingle.event) := [b800,b801,b802,b803,b804,b805,b806,b807,b808,b809,b810,b811,b812,b813,b814,b815,b816,b817,b818,b819,b820,b821,b822,b823,b824,b825,b826,b827,b828,b829,b830,b831,b832,b833,b834,b835,b836,b837,b838,b839,b840,b841,b842,b843,b844,b845,b846,b847,b848,b849,b850,b851,b852,b853,b854,b855,b856,b857,b858,b859,b860,b861,b862,b863,b864,b865,b866,b867,b868,b869,b870,b871,b872,b873,b874,b875,b876,b877,b878,b879,b880,b881]
theorem hm8 : HardinMask.cover (g8.flatMap Bucket.ids) = 0x1000000800003800001c000010000000000000000000000000000000000000800000400000010000008000004000020000001000000000000400000c000006000007000001810841c0000120000030000040000000000000000000000000000004200002e0000170000000000040000000000010000008000038000000100000080000000000020000010000000000004000000000000000000800000000000200000600000300000180000060000030000030000008000006000003000001800000c00000c000002000000000000000000000000000000000000000000400001c00000108000084000000000021000013000009800001c000026000007000001800000000002000000000000800003800001c00000e0000000000000000000100000000000040000000000000000008000002000000000000800000000000000000200000100000000000001084230842118000008000000000002000003800001c00000c10842400000000000002108400000000000030000018000018000004000003800001c00000c0000060000060000010000000000000000000000000000000000000000003000001000000c01084000000300000100210f000000800000c00000e0000000000000000000000001080000420000000000108000000000000000042000000000010800000e00000700001300000000000000000000000030000018000088000026000013000001800000c00000c000022000008000004000002000000000000800000180000040000220000110000018000004000030000018000008000000000002000003800001c00000e0000060000020000000000000000000000000000000000000e000007000007000001800003800000c000003800001c00000e000007000007000001800003800000400000600000000000000000000000000000000000000000000004001002000981084000800200400e0000008800000c00002200001000000000000400000c00000e00000300000004000002000011000008800000400000204211802108c00000400000000000100210900108400000060000030000030000008008007004003800001800000c00000c00000200200000108000080000000000000000010800010844000002000001002108000000000842000000000000000 := by decide +kernel
theorem hl8 : (g8.flatMap Bucket.ids).length = 410 := by decide +kernel
end HardinVerified
namespace HardinVerified
open HistAudit
def b882 : Bucket HardinSingle.event := ⟨⟨9464659987,1,0,0⟩,[465],by decide +kernel⟩
def b883 : Bucket HardinSingle.event := ⟨⟨9464660242,2,0,0⟩,[1190,1265],by decide +kernel⟩
def b884 : Bucket HardinSingle.event := ⟨⟨9464660260,3,0,0⟩,[290,340,490],by decide +kernel⟩
def b885 : Bucket HardinSingle.event := ⟨⟨9464660515,2,0,0⟩,[1165,1240],by decide +kernel⟩
def b886 : Bucket HardinSingle.event := ⟨⟨9464660533,80,10,0⟩,[210,285,310,335,460,485,1160,1185,1235,1260],by decide +kernel⟩
def b887 : Bucket HardinSingle.event := ⟨⟨9464664630,9,0,0⟩,[3405,3480,3505,3530,3655,3680,3930,4280,4330],by decide +kernel⟩
def b888 : Bucket HardinSingle.event := ⟨⟨9464730182,6,0,0⟩,[5030,5105,5130,5155,5280,5305],by decide +kernel⟩
def b889 : Bucket HardinSingle.event := ⟨⟨9465779014,14,0,0⟩,[6030,6105,6305,6330,6455,6480,6555,6580,6655,6730,6755,6780,6805,6830],by decide +kernel⟩
def b890 : Bucket HardinSingle.event := ⟨⟨9479131137,2,0,0⟩,[3420,3520],by decide +kernel⟩
def b891 : Bucket HardinSingle.event := ⟨⟨9479204866,1,0,0⟩,[3670],by decide +kernel⟩
def b892 : Bucket HardinSingle.event := ⟨⟨9480249345,2,0,0⟩,[3270,3370],by decide +kernel⟩
def b893 : Bucket HardinSingle.event := ⟨⟨9480318977,1,0,0⟩,[1970],by decide +kernel⟩
def b894 : Bucket HardinSingle.event := ⟨⟨9480323074,2,0,0⟩,[3495,3545],by decide +kernel⟩
def b895 : Bucket HardinSingle.event := ⟨⟨9480323075,1,0,0⟩,[4345],by decide +kernel⟩
def b896 : Bucket HardinSingle.event := ⟨⟨9480323091,1,0,0⟩,[2195],by decide +kernel⟩
def b897 : Bucket HardinSingle.event := ⟨⟨9480323092,1,0,0⟩,[3695],by decide +kernel⟩
def b898 : Bucket HardinSingle.event := ⟨⟨9481367553,1,0,0⟩,[3170],by decide +kernel⟩
def b899 : Bucket HardinSingle.event := ⟨⟨9481367826,1,0,0⟩,[6170],by decide +kernel⟩
def b900 : Bucket HardinSingle.event := ⟨⟨9481437185,2,0,0⟩,[1320,1870],by decide +kernel⟩
def b901 : Bucket HardinSingle.event := ⟨⟨9481437458,2,0,0⟩,[6070,6620],by decide +kernel⟩
def b902 : Bucket HardinSingle.event := ⟨⟨9481437475,1,0,0⟩,[4720],by decide +kernel⟩
def b903 : Bucket HardinSingle.event := ⟨⟨9481437731,2,0,0⟩,[5895,6370],by decide +kernel⟩
def b904 : Bucket HardinSingle.event := ⟨⟨9481437748,2,0,0⟩,[4595,6270],by decide +kernel⟩
def b905 : Bucket HardinSingle.event := ⟨⟨9481441282,2,0,0⟩,[3415,3515],by decide +kernel⟩
def b906 : Bucket HardinSingle.event := ⟨⟨9481441283,1,0,0⟩,[4290],by decide +kernel⟩
def b907 : Bucket HardinSingle.event := ⟨⟨9481441299,1,0,0⟩,[2165],by decide +kernel⟩
def b908 : Bucket HardinSingle.event := ⟨⟨9481441300,1,0,0⟩,[3665],by decide +kernel⟩
def b909 : Bucket HardinSingle.event := ⟨⟨9481441555,2,0,0⟩,[3265,3365],by decide +kernel⟩
def b910 : Bucket HardinSingle.event := ⟨⟨9481441556,1,0,0⟩,[3940],by decide +kernel⟩
def b911 : Bucket HardinSingle.event := ⟨⟨9481441572,2,0,0⟩,[1490,1965],by decide +kernel⟩
def b912 : Bucket HardinSingle.event := ⟨⟨9481441573,5,0,0⟩,[2190,3490,3540,3690,4340],by decide +kernel⟩
def b913 : Bucket HardinSingle.event := ⟨⟨9481441828,2,0,0⟩,[3165,6165],by decide +kernel⟩
def b914 : Bucket HardinSingle.event := ⟨⟨9481441845,9,0,0⟩,[1315,1865,4590,4715,5890,6065,6265,6365,6615],by decide +kernel⟩
def b915i0 : List ℕ := [1310,1485,1860,1960,2160,2185,3160,3260,3360,3410,3485,3510,3535,3660,3685,3935,4285,4335]
theorem b915h0 : collect HardinSingle.event 9481441846 b915i0=some (134,18,0) := by decide +kernel
def b915i1 : List ℕ := [4585,4710,5885,6060,6160,6260,6360,6610]
theorem b915h1 : collect HardinSingle.event 9481441846 b915i1=some (54,8,0) := by decide +kernel
def b915 : Bucket HardinSingle.event := ⟨⟨9481441846,188,26,0⟩,b915i0++b915i1,(collect_append b915i0 (b915i1) b915h0 b915h1)⟩
def b916 : Bucket HardinSingle.event := ⟨⟨9730854913,2,0,0⟩,[671,746],by decide +kernel⟩
def b917 : Bucket HardinSingle.event := ⟨⟨9730924562,1,0,0⟩,[846],by decide +kernel⟩
def b918 : Bucket HardinSingle.event := ⟨⟨9731973121,2,0,0⟩,[371,646],by decide +kernel⟩
def b919 : Bucket HardinSingle.event := ⟨⟨9731973411,1,0,0⟩,[521],by decide +kernel⟩
def b920 : Bucket HardinSingle.event := ⟨⟨9732042770,2,0,0⟩,[721,771],by decide +kernel⟩
def b921 : Bucket HardinSingle.event := ⟨⟨9732042787,1,0,0⟩,[871],by decide +kernel⟩
def b922 : Bucket HardinSingle.event := ⟨⟨9733091329,2,0,0⟩,[246,621],by decide +kernel⟩
def b923 : Bucket HardinSingle.event := ⟨⟨9733091602,2,0,0⟩,[1046,1221],by decide +kernel⟩
def b924 : Bucket HardinSingle.event := ⟨⟨9733091875,2,0,0⟩,[971,1121],by decide +kernel⟩
def b925 : Bucket HardinSingle.event := ⟨⟨9733160978,2,0,0⟩,[666,741],by decide +kernel⟩
def b926 : Bucket HardinSingle.event := ⟨⟨9733160995,1,0,0⟩,[841],by decide +kernel⟩
def b927 : Bucket HardinSingle.event := ⟨⟨9733161251,3,0,0⟩,[366,516,641],by decide +kernel⟩
def b928 : Bucket HardinSingle.event := ⟨⟨9733161268,3,0,0⟩,[716,766,866],by decide +kernel⟩
def b929 : Bucket HardinSingle.event := ⟨⟨9733161524,6,0,0⟩,[241,616,966,1041,1116,1216],by decide +kernel⟩
def b930 : Bucket HardinSingle.event := ⟨⟨9733161541,109,15,0⟩,[236,361,511,611,636,661,711,736,761,836,861,961,1036,1111,1211],by decide +kernel⟩
def b931 : Bucket HardinSingle.event := ⟨⟨9733231190,14,0,0⟩,[3431,3556,3706,3831,3906,4006,4056,4081,4106,4181,4206,4356,4431,4481],by decide +kernel⟩
def b932 : Bucket HardinSingle.event := ⟨⟨9734280022,17,0,0⟩,[5056,5181,5331,5456,5531,5581,5656,5731,6056,6131,6156,6181,6256,6356,6406,6606,6681],by decide +kernel⟩
def b933 : Bucket HardinSingle.event := ⟨⟨9747632129,2,0,0⟩,[5045,5145],by decide +kernel⟩
def b934 : Bucket HardinSingle.event := ⟨⟨9747636243,1,0,0⟩,[2995],by decide +kernel⟩
def b935 : Bucket HardinSingle.event := ⟨⟨9747705874,1,0,0⟩,[5295],by decide +kernel⟩
def b936 : Bucket HardinSingle.event := ⟨⟨9747705875,1,0,0⟩,[2595],by decide +kernel⟩
def b937 : Bucket HardinSingle.event := ⟨⟨9748750337,2,0,0⟩,[4645,5020],by decide +kernel⟩
def b938 : Bucket HardinSingle.event := ⟨⟨9748750627,1,0,0⟩,[4895],by decide +kernel⟩
def b939 : Bucket HardinSingle.event := ⟨⟨9748754451,1,0,0⟩,[2795],by decide +kernel⟩
def b940 : Bucket HardinSingle.event := ⟨⟨9748754724,1,0,0⟩,[1745],by decide +kernel⟩
def b941 : Bucket HardinSingle.event := ⟨⟨9748824082,2,0,0⟩,[5120,5170],by decide +kernel⟩
def b942 : Bucket HardinSingle.event := ⟨⟨9748824083,3,0,0⟩,[2420,2470,3045],by decide +kernel⟩
def b943 : Bucket HardinSingle.event := ⟨⟨9748824100,2,0,0⟩,[2620,5320],by decide +kernel⟩
def b944 : Bucket HardinSingle.event := ⟨⟨9749868545,2,0,0⟩,[4570,4995],by decide +kernel⟩
def b945 : Bucket HardinSingle.event := ⟨⟨9749868818,2,0,0⟩,[6245,6720],by decide +kernel⟩
def b946 : Bucket HardinSingle.event := ⟨⟨9749868835,1,0,0⟩,[4870],by decide +kernel⟩
def b947 : Bucket HardinSingle.event := ⟨⟨9749869091,2,0,0⟩,[5970,6445],by decide +kernel⟩
def b948 : Bucket HardinSingle.event := ⟨⟨9749869108,2,0,0⟩,[4620,6295],by decide +kernel⟩
def b949 : Bucket HardinSingle.event := ⟨⟨9749942290,2,0,0⟩,[5040,5140],by decide +kernel⟩
def b950 : Bucket HardinSingle.event := ⟨⟨9749942291,3,0,0⟩,[2365,2440,2990],by decide +kernel⟩
def b951 : Bucket HardinSingle.event := ⟨⟨9749942308,2,0,0⟩,[2590,5290],by decide +kernel⟩
def b952 : Bucket HardinSingle.event := ⟨⟨9749942563,3,0,0⟩,[4640,4890,5015],by decide +kernel⟩
def b953 : Bucket HardinSingle.event := ⟨⟨9749942564,4,0,0⟩,[1540,1740,1990,2790],by decide +kernel⟩
def b954 : Bucket HardinSingle.event := ⟨⟨9749942581,7,0,0⟩,[2415,2465,2615,3040,5115,5165,5315],by decide +kernel⟩
def b955 : Bucket HardinSingle.event := ⟨⟨9749942836,9,0,0⟩,[4565,4615,4865,4990,5965,6240,6290,6440,6715],by decide +kernel⟩
def b956 : Bucket HardinSingle.event := ⟨⟨9749942837,6,0,0⟩,[1340,1890,5915,6090,6390,6640],by decide +kernel⟩
def b957i0 : List ℕ := [1335,1535,1735,1885,1985,2360,2410,2435,2460,2585,2610,2785,2985,3035,4560,4610,4635,4860]
theorem b957h0 : collect HardinSingle.event 9749942854 b957i0=some (132,18,0) := by decide +kernel
def b957i1 : List ℕ := [4885,4985,5010,5035,5110,5135,5160,5285,5310,5910,5960,6085,6235,6285,6385,6435,6635,6710]
theorem b957h1 : collect HardinSingle.event 9749942854 b957i1=some (126,18,0) := by decide +kernel
def b957 : Bucket HardinSingle.event := ⟨⟨9749942854,258,36,0⟩,b957i0++b957i1,(collect_append b957i0 (b957i1) b957h0 b957h1)⟩
def b958 : Bucket HardinSingle.event := ⟨⟨10016137234,2,0,0⟩,[4021,4096],by decide +kernel⟩
def b959 : Bucket HardinSingle.event := ⟨⟨10016137251,1,0,0⟩,[4446],by decide +kernel⟩
def b960 : Bucket HardinSingle.event := ⟨⟨10016206883,1,0,0⟩,[4196],by decide +kernel⟩
def b961 : Bucket HardinSingle.event := ⟨⟨10017255442,2,0,0⟩,[3571,3921],by decide +kernel⟩
def b962 : Bucket HardinSingle.event := ⟨⟨10017255459,1,0,0⟩,[4371],by decide +kernel⟩
def b963 : Bucket HardinSingle.event := ⟨⟨10017255715,2,0,0⟩,[2221,2946],by decide +kernel⟩
def b964 : Bucket HardinSingle.event := ⟨⟨10017255732,2,0,0⟩,[2321,3721],by decide +kernel⟩
def b965 : Bucket HardinSingle.event := ⟨⟨10017325091,3,0,0⟩,[4071,4121,4496],by decide +kernel⟩
def b966 : Bucket HardinSingle.event := ⟨⟨10017325108,1,0,0⟩,[4221],by decide +kernel⟩
def b967 : Bucket HardinSingle.event := ⟨⟨10018373650,2,0,0⟩,[3446,3846],by decide +kernel⟩
def b968 : Bucket HardinSingle.event := ⟨⟨10018373923,3,0,0⟩,[2121,2896,3321],by decide +kernel⟩
def b969 : Bucket HardinSingle.event := ⟨⟨10018374196,9,0,0⟩,[1521,1721,2521,3246,4771,5221,5371,5621,6221],by decide +kernel⟩
def b970 : Bucket HardinSingle.event := ⟨⟨10018443299,3,0,0⟩,[4016,4091,4441],by decide +kernel⟩
def b971 : Bucket HardinSingle.event := ⟨⟨10018443316,1,0,0⟩,[4191],by decide +kernel⟩
def b972 : Bucket HardinSingle.event := ⟨⟨10018443572,7,0,0⟩,[2216,2316,2941,3566,3716,3916,4366],by decide +kernel⟩
def b973 : Bucket HardinSingle.event := ⟨⟨10018443589,4,0,0⟩,[4066,4116,4216,4491],by decide +kernel⟩
def b974 : Bucket HardinSingle.event := ⟨⟨10018443845,14,0,0⟩,[1516,1716,2116,2516,2891,3241,3316,3441,3841,4766,5216,5366,5616,6216],by decide +kernel⟩
def b975i0 : List ℕ := [1511,1711,2111,2211,2311,2511,2886,2936,3236,3311,3436,3561,3711,3836,3911,4011,4061,4086]
theorem b975h0 : collect HardinSingle.event 10018443862 b975i0=some (119,18,0) := by decide +kernel
def b975i1 : List ℕ := [4111,4186,4211,4361,4436,4486,4761,5211,5361,5611,6211]
theorem b975h1 : collect HardinSingle.event 10018443862 b975i1=some (62,11,0) := by decide +kernel
def b975 : Bucket HardinSingle.event := ⟨⟨10018443862,181,29,0⟩,b975i0++b975i1,(collect_append b975i0 (b975i1) b975h0 b975h1)⟩
def b976 : Bucket HardinSingle.event := ⟨⟨12886999297,1,0,0⟩,[174],by decide +kernel⟩
def b977 : Bucket HardinSingle.event := ⟨⟨12888048129,1,0,0⟩,[169],by decide +kernel⟩
def b978 : Bucket HardinSingle.event := ⟨⟨12888048385,7,1,0⟩,[164],by decide +kernel⟩
def b979 : Bucket HardinSingle.event := ⟨⟨12888048913,1,0,0⟩,[3104],by decide +kernel⟩
def b980 : Bucket HardinSingle.event := ⟨⟨12889097217,2,0,0⟩,[809,909],by decide +kernel⟩
def b981 : Bucket HardinSingle.event := ⟨⟨12889097473,3,0,0⟩,[4154,4254,4529],by decide +kernel⟩
def g9 : List (Bucket HardinSingle.event) := [b882,b883,b884,b885,b886,b887,b888,b889,b890,b891,b892,b893,b894,b895,b896,b897,b898,b899,b900,b901,b902,b903,b904,b905,b906,b907,b908,b909,b910,b911,b912,b913,b914,b915,b916,b917,b918,b919,b920,b921,b922,b923,b924,b925,b926,b927,b928,b929,b930,b931,b932,b933,b934,b935,b936,b937,b938,b939,b940,b941,b942,b943,b944,b945,b946,b947,b948,b949,b950,b951,b952,b953,b954,b955,b956,b957,b958,b959,b960,b961,b962,b963,b964,b965,b966,b967,b968,b969,b970,b971,b972,b973,b974,b975,b976,b977,b978,b979,b980,b981]
theorem hm9 : HardinMask.cover (g9.flatMap Bucket.ids) = 0x4000002000001000000800000401084000000200000080010800108440000010000008000000000000000001000000802108000000400042000421100000040000020084200042110021080021080000002004211000000800000200042000421100000040000000000000042100000000000840008420000000000000000000000000000000000000080000000000000000010000000021080000002000000000000800000000000000000100000000000000000000084200000008010842008421000000000000002108000000200421080210840108420000000000010021084010840008420000000000000000000000842000421000000000000000000000084200000000010840000000000000002108001084000842000421000000020000000108420000000042108000000000000008421002108400000000042100000040000000210840108420000004000000021084010842008421000000002108400000000000000010840210840000000000000042108000000000000000000000000002108400842100421080000000000000000000084210021084010842008421000000004210801084200000000421000000000210800000000042100042100000000000000004210000000000000100000000000000210800000000084200000000042100000000010840000000000000000000000842000000000000000000000000000000000000000010840008420000000000000002108000000000421000010800108400000000002100000000021080000000000000000000002108000842000021000000000210800000000000000000000000000000420004210000000000000000042000421000000000000000000000000000021080021080000000000000000000000000000000000000000010800210800004200000000000000000000000000000000000108001084000000000021000010800210800004200002100000000021080000000000000004210000000000000000842000000000000200000000084200042100000020000000008420004210002108000000000842000421000210800000000000000000000021080000420000210000000000000000000000842000010800000400004200000000042100000040000000042100000000000000000000000000000000000000000 := by decide +kernel
theorem hl9 : (g9.flatMap Bucket.ids).length = 391 := by decide +kernel
end HardinVerified
namespace HardinVerified
open HistAudit
def b982 : Bucket HardinSingle.event := ⟨⟨12889163041,1,0,0⟩,[4404],by decide +kernel⟩
def b983 : Bucket HardinSingle.event := ⟨⟨12890211601,3,0,0⟩,[2559,2684,3109],by decide +kernel⟩
def b984 : Bucket HardinSingle.event := ⟨⟨12890281250,1,0,0⟩,[2834],by decide +kernel⟩
def b985 : Bucket HardinSingle.event := ⟨⟨13154385921,1,0,0⟩,[199],by decide +kernel⟩
def b986 : Bucket HardinSingle.event := ⟨⟨13155500033,1,0,0⟩,[124],by decide +kernel⟩
def b987 : Bucket HardinSingle.event := ⟨⟨13156548865,1,0,0⟩,[194],by decide +kernel⟩
def b988 : Bucket HardinSingle.event := ⟨⟨13156549137,1,0,0⟩,[119],by decide +kernel⟩
def b989 : Bucket HardinSingle.event := ⟨⟨13156549393,16,2,0⟩,[114,189],by decide +kernel⟩
def b990 : Bucket HardinSingle.event := ⟨⟨13156549921,2,0,0⟩,[2904,3054],by decide +kernel⟩
def b991 : Bucket HardinSingle.event := ⟨⟨13156549938,1,0,0⟩,[3029],by decide +kernel⟩
def b992 : Bucket HardinSingle.event := ⟨⟨13157598225,3,0,0⟩,[1059,1084,1134],by decide +kernel⟩
def b993 : Bucket HardinSingle.event := ⟨⟨13157598481,5,0,0⟩,[5554,5629,5679,5754,5779],by decide +kernel⟩
def b994 : Bucket HardinSingle.event := ⟨⟨13157663777,2,0,0⟩,[709,859],by decide +kernel⟩
def b995 : Bucket HardinSingle.event := ⟨⟨13157664049,4,0,0⟩,[4054,4204,4354,4479],by decide +kernel⟩
def b996 : Bucket HardinSingle.event := ⟨⟨13157668147,1,0,0⟩,[4329],by decide +kernel⟩
def b997 : Bucket HardinSingle.event := ⟨⟨13158712609,5,0,0⟩,[2134,2484,2634,2909,3059],by decide +kernel⟩
def b998 : Bucket HardinSingle.event := ⟨⟨13158782258,4,0,0⟩,[2409,2609,2784,3034],by decide +kernel⟩
def b999 : Bucket HardinSingle.event := ⟨⟨13158786355,1,0,0⟩,[2759],by decide +kernel⟩
def b1000 : Bucket HardinSingle.event := ⟨⟨13174449187,1,0,0⟩,[759],by decide +kernel⟩
def b1001 : Bucket HardinSingle.event := ⟨⟨13174449460,1,0,0⟩,[4104],by decide +kernel⟩
def b1002 : Bucket HardinSingle.event := ⟨⟨13175498019,1,0,0⟩,[3334],by decide +kernel⟩
def b1003 : Bucket HardinSingle.event := ⟨⟨13175563571,1,0,0⟩,[2184],by decide +kernel⟩
def b1004 : Bucket HardinSingle.event := ⟨⟨13175567668,1,0,0⟩,[2459],by decide +kernel⟩
def b1005 : Bucket HardinSingle.event := ⟨⟨13422886913,1,0,0⟩,[149],by decide +kernel⟩
def b1006 : Bucket HardinSingle.event := ⟨⟨13425049873,1,0,0⟩,[144],by decide +kernel⟩
def b1007 : Bucket HardinSingle.event := ⟨⟨13425050129,1,0,0⟩,[94],by decide +kernel⟩
def b1008 : Bucket HardinSingle.event := ⟨⟨13425050401,16,2,0⟩,[89,139],by decide +kernel⟩
def b1009 : Bucket HardinSingle.event := ⟨⟨13425050929,2,0,0⟩,[2879,2929],by decide +kernel⟩
def b1010 : Bucket HardinSingle.event := ⟨⟨13425050946,2,0,0⟩,[3004,3079],by decide +kernel⟩
def b1011 : Bucket HardinSingle.event := ⟨⟨13426099233,2,0,0⟩,[1034,1109],by decide +kernel⟩
def b1012 : Bucket HardinSingle.event := ⟨⟨13426099489,3,0,0⟩,[5529,5654,5729],by decide +kernel⟩
def b1013 : Bucket HardinSingle.event := ⟨⟨13426164785,3,0,0⟩,[684,784,884],by decide +kernel⟩
def b1014 : Bucket HardinSingle.event := ⟨⟨13426165057,5,0,0⟩,[4029,4129,4229,4454,4504],by decide +kernel⟩
def b1015 : Bucket HardinSingle.event := ⟨⟨13426169155,2,0,0⟩,[4304,4379],by decide +kernel⟩
def b1016 : Bucket HardinSingle.event := ⟨⟨13427213617,5,0,0⟩,[2109,2309,2509,2884,2934],by decide +kernel⟩
def b1017 : Bucket HardinSingle.event := ⟨⟨13427283266,5,0,0⟩,[2384,2534,2659,3009,3084],by decide +kernel⟩
def b1018 : Bucket HardinSingle.event := ⟨⟨13427287363,2,0,0⟩,[2734,2809],by decide +kernel⟩
def b1019 : Bucket HardinSingle.event := ⟨⟨13438550017,1,0,0⟩,[74],by decide +kernel⟩
def b1020 : Bucket HardinSingle.event := ⟨⟨13441830913,1,0,0⟩,[69],by decide +kernel⟩
def b1021 : Bucket HardinSingle.event := ⟨⟨13441831714,9,1,0⟩,[64],by decide +kernel⟩
def b1022 : Bucket HardinSingle.event := ⟨⟨13441832242,1,0,0⟩,[4879],by decide +kernel⟩
def b1023 : Bucket HardinSingle.event := ⟨⟨13441832259,1,0,0⟩,[2854],by decide +kernel⟩
def b1024 : Bucket HardinSingle.event := ⟨⟨13441832260,1,0,0⟩,[2979],by decide +kernel⟩
def b1025 : Bucket HardinSingle.event := ⟨⟨13442880546,2,0,0⟩,[1184,1234],by decide +kernel⟩
def b1026 : Bucket HardinSingle.event := ⟨⟨13442880802,3,0,0⟩,[6329,6454,6479],by decide +kernel⟩
def b1027 : Bucket HardinSingle.event := ⟨⟨13442946098,1,0,0⟩,[1009],by decide +kernel⟩
def b1028 : Bucket HardinSingle.event := ⟨⟨13442946370,2,0,0⟩,[5504,5704],by decide +kernel⟩
def b1029 : Bucket HardinSingle.event := ⟨⟨13442950195,3,0,0⟩,[659,734,834],by decide +kernel⟩
def b1030 : Bucket HardinSingle.event := ⟨⟨13442950468,5,0,0⟩,[4004,4079,4179,4279,4429],by decide +kernel⟩
def b1031 : Bucket HardinSingle.event := ⟨⟨13443994930,3,0,0⟩,[4634,4859,4884],by decide +kernel⟩
def b1032 : Bucket HardinSingle.event := ⟨⟨13443999027,2,0,0⟩,[3259,3384],by decide +kernel⟩
def b1033 : Bucket HardinSingle.event := ⟨⟨13444064579,4,0,0⟩,[2084,2259,2859,3284],by decide +kernel⟩
def b1034 : Bucket HardinSingle.event := ⟨⟨13444068676,6,0,0⟩,[2159,2359,2434,2584,2709,2984],by decide +kernel⟩
def b1035 : Bucket HardinSingle.event := ⟨⟨13459661859,2,0,0⟩,[1209,1259],by decide +kernel⟩
def b1036 : Bucket HardinSingle.event := ⟨⟨13459662115,2,0,0⟩,[6404,6779],by decide +kernel⟩
def b1037 : Bucket HardinSingle.event := ⟨⟨13460776243,2,0,0⟩,[4709,5859],by decide +kernel⟩
def b1038 : Bucket HardinSingle.event := ⟨⟨13460780340,3,0,0⟩,[3309,3359,5009],by decide +kernel⟩
def b1039 : Bucket HardinSingle.event := ⟨⟨13692436753,1,0,0⟩,[173],by decide +kernel⟩
def b1040 : Bucket HardinSingle.event := ⟨⟨13693551137,1,0,0⟩,[168],by decide +kernel⟩
def b1041 : Bucket HardinSingle.event := ⟨⟨13693551409,7,1,0⟩,[163],by decide +kernel⟩
def b1042 : Bucket HardinSingle.event := ⟨⟨13693551937,1,0,0⟩,[2954],by decide +kernel⟩
def b1043 : Bucket HardinSingle.event := ⟨⟨13693551954,1,0,0⟩,[3103],by decide +kernel⟩
def b1044 : Bucket HardinSingle.event := ⟨⟨13694600497,1,0,0⟩,[5604],by decide +kernel⟩
def b1045 : Bucket HardinSingle.event := ⟨⟨13694665793,2,0,0⟩,[808,908],by decide +kernel⟩
def b1046 : Bucket HardinSingle.event := ⟨⟨13694666065,3,0,0⟩,[4153,4253,4528],by decide +kernel⟩
def b1047 : Bucket HardinSingle.event := ⟨⟨13694670163,1,0,0⟩,[4403],by decide +kernel⟩
def b1048 : Bucket HardinSingle.event := ⟨⟨13695714625,3,0,0⟩,[2234,2334,2959],by decide +kernel⟩
def b1049 : Bucket HardinSingle.event := ⟨⟨13695784274,3,0,0⟩,[2558,2683,3108],by decide +kernel⟩
def b1050 : Bucket HardinSingle.event := ⟨⟨13695788371,1,0,0⟩,[2833],by decide +kernel⟩
def b1051 : Bucket HardinSingle.event := ⟨⟨13708099585,1,0,0⟩,[198],by decide +kernel⟩
def b1052 : Bucket HardinSingle.event := ⟨⟨13709217793,1,0,0⟩,[123],by decide +kernel⟩
def b1053 : Bucket HardinSingle.event := ⟨⟨13710332177,1,0,0⟩,[193],by decide +kernel⟩
def b1054 : Bucket HardinSingle.event := ⟨⟨13710332450,1,0,0⟩,[118],by decide +kernel⟩
def b1055 : Bucket HardinSingle.event := ⟨⟨13710332722,16,2,0⟩,[113,188],by decide +kernel⟩
def b1056 : Bucket HardinSingle.event := ⟨⟨13710333250,2,0,0⟩,[4929,4954],by decide +kernel⟩
def b1057 : Bucket HardinSingle.event := ⟨⟨13710333267,2,0,0⟩,[2903,3053],by decide +kernel⟩
def b1058 : Bucket HardinSingle.event := ⟨⟨13710333268,1,0,0⟩,[3028],by decide +kernel⟩
def b1059 : Bucket HardinSingle.event := ⟨⟨13711381810,2,0,0⟩,[6379,6429],by decide +kernel⟩
def b1060 : Bucket HardinSingle.event := ⟨⟨13711447106,3,0,0⟩,[1058,1083,1133],by decide +kernel⟩
def b1061 : Bucket HardinSingle.event := ⟨⟨13711447378,5,0,0⟩,[5553,5628,5678,5753,5778],by decide +kernel⟩
def b1062 : Bucket HardinSingle.event := ⟨⟨13711451203,3,0,0⟩,[708,758,858],by decide +kernel⟩
def b1063 : Bucket HardinSingle.event := ⟨⟨13711451476,6,0,0⟩,[4053,4103,4203,4328,4353,4478],by decide +kernel⟩
def b1064 : Bucket HardinSingle.event := ⟨⟨13712495938,5,0,0⟩,[4684,4784,4834,4934,4959],by decide +kernel⟩
def b1065 : Bucket HardinSingle.event := ⟨⟨13712565587,7,0,0⟩,[2133,2283,2483,2633,2908,3058,3333],by decide +kernel⟩
def b1066 : Bucket HardinSingle.event := ⟨⟨13712569684,7,0,0⟩,[2183,2408,2458,2608,2758,2783,3033],by decide +kernel⟩
def b1067 : Bucket HardinSingle.event := ⟨⟨13723762689,1,0,0⟩,[73],by decide +kernel⟩
def b1068 : Bucket HardinSingle.event := ⟨⟨13724880897,1,0,0⟩,[148],by decide +kernel⟩
def b1069 : Bucket HardinSingle.event := ⟨⟨13725995009,1,0,0⟩,[98],by decide +kernel⟩
def b1070 : Bucket HardinSingle.event := ⟨⟨13727113217,1,0,0⟩,[68],by decide +kernel⟩
def b1071 : Bucket HardinSingle.event := ⟨⟨13727113490,1,0,0⟩,[143],by decide +kernel⟩
def b1072 : Bucket HardinSingle.event := ⟨⟨13727113762,1,0,0⟩,[93],by decide +kernel⟩
def b1073 : Bucket HardinSingle.event := ⟨⟨13727114035,25,3,0⟩,[63,88,138],by decide +kernel⟩
def b1074 : Bucket HardinSingle.event := ⟨⟨13727114563,2,0,0⟩,[4904,6004],by decide +kernel⟩
def b1075 : Bucket HardinSingle.event := ⟨⟨13727114580,3,0,0⟩,[2878,2928,4878],by decide +kernel⟩
def b1076 : Bucket HardinSingle.event := ⟨⟨13727114581,4,0,0⟩,[2853,2978,3003,3078],by decide +kernel⟩
def b1077 : Bucket HardinSingle.event := ⟨⟨13728163123,2,0,0⟩,[6354,6754],by decide +kernel⟩
def b1078 : Bucket HardinSingle.event := ⟨⟨13728228419,6,0,0⟩,[1033,1108,1183,1208,1233,1258],by decide +kernel⟩
def b1079 : Bucket HardinSingle.event := ⟨⟨13728228691,9,0,0⟩,[5528,5578,5653,5728,6328,6403,6453,6478,6778],by decide +kernel⟩
def b1080 : Bucket HardinSingle.event := ⟨⟨13728232516,7,0,0⟩,[658,683,733,783,833,883,1008],by decide +kernel⟩
def b1081 : Bucket HardinSingle.event := ⟨⟨13728232789,14,0,0⟩,[4003,4028,4078,4128,4178,4228,4278,4303,4378,4428,4453,4503,5503,5703],by decide +kernel⟩
def g10 : List (Bucket HardinSingle.event) := [b982,b983,b984,b985,b986,b987,b988,b989,b990,b991,b992,b993,b994,b995,b996,b997,b998,b999,b1000,b1001,b1002,b1003,b1004,b1005,b1006,b1007,b1008,b1009,b1010,b1011,b1012,b1013,b1014,b1015,b1016,b1017,b1018,b1019,b1020,b1021,b1022,b1023,b1024,b1025,b1026,b1027,b1028,b1029,b1030,b1031,b1032,b1033,b1034,b1035,b1036,b1037,b1038,b1039,b1040,b1041,b1042,b1043,b1044,b1045,b1046,b1047,b1048,b1049,b1050,b1051,b1052,b1053,b1054,b1055,b1056,b1057,b1058,b1059,b1060,b1061,b1062,b1063,b1064,b1065,b1066,b1067,b1068,b1069,b1070,b1071,b1072,b1073,b1074,b1075,b1076,b1077,b1078,b1079,b1080,b1081]
theorem hm10 : HardinMask.cover (g10.flatMap Bucket.ids) = 0xc00000400000000000000000000000000000000000000000000000000000000000000000000c000006000002000001800000800000400000300000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000080000000000000000000c000006000003000001800000c0000060000030000010000004000006000003000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000084000042000001000010c000080000040000000000010000000000000000002000001000000000000400000000000000000000000001000001800000c000006000003000001800000c000006000003000001800000c000002000003000001800000c000002000003000001800000c000006000003000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000008000006000002000001000000800000000000000000000000000000000000030800010c0000c6000063000021800010c000084000043000031800010c00008600006000002000001800000c0000040000020000018000008000006000003000001000000c000004000002000001800000c00000400000300000100000080000040000020000008000008000004000000000001800000800000600000200000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000060000030000018000000000006000003000001800000c0000060000030000000000000000000000001000001800000c000006000001000001800000c000006000003000001800000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c63000210800318c0018c60004630006318000000000000000 := by decide +kernel
theorem hl10 : (g10.flatMap Bucket.ids).length = 250 := by decide +kernel
end HardinVerified
namespace HardinVerified
open HistAudit
def b1082 : Bucket HardinSingle.event := ⟨⟨13729277251,9,0,0⟩,[4659,4734,4809,4909,5834,5934,5984,6009,6534],by decide +kernel⟩
def b1083 : Bucket HardinSingle.event := ⟨⟨13729346900,16,0,0⟩,[2108,2208,2308,2508,2883,2933,3258,3308,3358,3383,4633,4708,4858,4883,5008,5858],by decide +kernel⟩
def b1084 : Bucket HardinSingle.event := ⟨⟨13729350997,17,0,0⟩,[2083,2158,2258,2358,2383,2433,2533,2583,2658,2708,2733,2808,2858,2983,3008,3083,3283],by decide +kernel⟩
def b1085 : Bucket HardinSingle.event := ⟨⟨13740539905,7,1,0⟩,[72],by decide +kernel⟩
def b1086 : Bucket HardinSingle.event := ⟨⟨13741658113,16,2,0⟩,[147,197],by decide +kernel⟩
def b1087 : Bucket HardinSingle.event := ⟨⟨13742776321,16,2,0⟩,[97,122],by decide +kernel⟩
def b1088 : Bucket HardinSingle.event := ⟨⟨13742776594,9,1,0⟩,[172],by decide +kernel⟩
def b1089 : Bucket HardinSingle.event := ⟨⟨13743894529,7,1,0⟩,[67],by decide +kernel⟩
def b1090 : Bucket HardinSingle.event := ⟨⟨13743894802,16,2,0⟩,[142,192],by decide +kernel⟩
def b1091 : Bucket HardinSingle.event := ⟨⟨13743895075,25,3,0⟩,[92,117,167],by decide +kernel⟩
def b1092 : Bucket HardinSingle.event := ⟨⟨13743895348,382,96,6⟩,[62,87,112,137,162,187],by decide +kernel⟩
def b1093 : Bucket HardinSingle.event := ⟨⟨13743895638,5,0,0⟩,[2976,3001,3026,3076,3101],by decide +kernel⟩
def b1094 : Bucket HardinSingle.event := ⟨⟨13743895893,5,0,0⟩,[2953,4903,4928,4953,6003],by decide +kernel⟩
def b1095 : Bucket HardinSingle.event := ⟨⟨13743895894,116,16,0⟩,[2852,2877,2902,2927,2952,2977,3002,3027,3052,3077,3102,4877,4902,4927,4952,6002],by decide +kernel⟩
def b1096 : Bucket HardinSingle.event := ⟨⟨13743965014,5,0,0⟩,[4276,4301,4326,4376,4401],by decide +kernel⟩
def b1097 : Bucket HardinSingle.event := ⟨⟨13743969094,5,0,0⟩,[2705,2730,2755,2805,2830],by decide +kernel⟩
def b1098 : Bucket HardinSingle.event := ⟨⟨13745010004,5,0,0⟩,[5603,6353,6378,6428,6753],by decide +kernel⟩
def b1099i0 : List ℕ := [657,682,707,732,757,782,807,832,857,882,907,1007,1032,1057,1082,1107,1132,1182]
theorem b1099h0 : collect HardinSingle.event 13745013829 b1099i0=some (139,18,0) := by decide +kernel
def b1099i1 : List ℕ := [1207,1232,1257]
theorem b1099h1 : collect HardinSingle.event 13745013829 b1099i1=some (20,3,0) := by decide +kernel
def b1099 : Bucket HardinSingle.event := ⟨⟨13745013829,159,21,0⟩,b1099i0++b1099i1,(collect_append b1099i0 (b1099i1) b1099h0 b1099h1)⟩
def b1100i0 : List ℕ := [4002,4027,4052,4077,4102,4127,4152,4177,4202,4227,4252,4277,4302,4327,4352,4377,4402,4427]
theorem b1100h0 : collect HardinSingle.event 13745014102 b1100i0=some (135,18,0) := by decide +kernel
def b1100i1 : List ℕ := [4452,4477,4502,4527,5502,5527,5552,5577,5602,5627,5652,5677,5702,5727,5752,5777,6327,6352]
theorem b1100h1 : collect HardinSingle.event 13745014102 b1100i1=some (141,18,0) := by decide +kernel
def b1100i2 : List ℕ := [6377,6402,6427,6452,6477,6752,6777]
theorem b1100h2 : collect HardinSingle.event 13745014102 b1100i2=some (47,7,0) := by decide +kernel
def b1100 : Bucket HardinSingle.event := ⟨⟨13745014102,323,43,0⟩,b1100i0++b1100i1++b1100i2,(collect_append b1100i0 (b1100i1++b1100i2) b1100h0 (collect_append b1100i1 (b1100i2) b1100h1 b1100h2))⟩
def b1101i0 : List ℕ := [2356,2381,2406,2431,2456,2531,2556,2581,2606,2656,2681,2706,2731,2756,2781,2806,2831,2981]
theorem b1101h0 : collect HardinSingle.event 13745083478 b1101i0=some (18,0,0) := by decide +kernel
def b1101i1 : List ℕ := [3006,3031,3081,3106]
theorem b1101h1 : collect HardinSingle.event 13745083478 b1101i1=some (4,0,0) := by decide +kernel
def b1101 : Bucket HardinSingle.event := ⟨⟨13745083478,22,0,0⟩,b1101i0++b1101i1,(collect_append b1101i0 (b1101i1) b1101h0 b1101h1)⟩
def b1102 : Bucket HardinSingle.event := ⟨⟨13746058564,5,0,0⟩,[4759,5884,5909,5959,6509],by decide +kernel⟩
def b1103i0 : List ℕ := [2233,2333,2958,4658,4683,4733,4758,4783,4808,4833,4908,4933,4958,5833,5883,5908,5933,5958]
theorem b1103h0 : collect HardinSingle.event 13746128213 b1103i0=some (18,0,0) := by decide +kernel
def b1103i1 : List ℕ := [5983,6008,6508,6533]
theorem b1103h1 : collect HardinSingle.event 13746128213 b1103i1=some (4,0,0) := by decide +kernel
def b1103 : Bucket HardinSingle.event := ⟨⟨13746128213,22,0,0⟩,b1103i0++b1103i1,(collect_append b1103i0 (b1103i1) b1103h0 b1103h1)⟩
def b1104i0 : List ℕ := [2082,2107,2132,2157,2182,2207,2232,2257,2282,2307,2332,2357,2382,2407,2432,2457,2482,2507]
theorem b1104h0 : collect HardinSingle.event 13746132310 b1104i0=some (130,18,0) := by decide +kernel
def b1104i1 : List ℕ := [2532,2557,2582,2607,2632,2657,2682,2707,2732,2757,2782,2807,2832,2857,2882,2907,2932,2957]
theorem b1104h1 : collect HardinSingle.event 13746132310 b1104i1=some (127,18,0) := by decide +kernel
def b1104i2 : List ℕ := [2982,3007,3032,3057,3082,3107,3257,3282,3307,3332,3357,3382,4632,4657,4682,4707,4732,4757]
theorem b1104h2 : collect HardinSingle.event 13746132310 b1104i2=some (124,18,0) := by decide +kernel
def b1104i3 : List ℕ := [4782,4807,4832,4857,4882,4907,4932,4957,5007,5832,5857,5882,5907,5932,5957,5982,6007,6507]
theorem b1104h3 : collect HardinSingle.event 13746132310 b1104i3=some (115,18,0) := by decide +kernel
def b1104i4 : List ℕ := [6532]
theorem b1104h4 : collect HardinSingle.event 13746132310 b1104i4=some (5,1,0) := by decide +kernel
def b1104 : Bucket HardinSingle.event := ⟨⟨13746132310,501,73,0⟩,b1104i0++b1104i1++b1104i2++b1104i3++b1104i4,(collect_append b1104i0 (b1104i1++b1104i2++b1104i3++b1104i4) b1104h0 (collect_append b1104i1 (b1104i2++b1104i3++b1104i4) b1104h1 (collect_append b1104i2 (b1104i3++b1104i4) b1104h2 (collect_append b1104i3 (b1104i4) b1104h3 b1104h4))))⟩
def b1105 : Bucket HardinSingle.event := ⟨⟨13760680758,5,0,0⟩,[3805,3855,3880,3955,3980],by decide +kernel⟩
def b1106 : Bucket HardinSingle.event := ⟨⟨13774098433,1,0,0⟩,[3820],by decide +kernel⟩
def b1107 : Bucket HardinSingle.event := ⟨⟨13775216641,2,0,0⟩,[3295,3395],by decide +kernel⟩
def b1108 : Bucket HardinSingle.event := ⟨⟨13775220738,1,0,0⟩,[3970],by decide +kernel⟩
def b1109 : Bucket HardinSingle.event := ⟨⟨13776334849,2,0,0⟩,[3195,3220],by decide +kernel⟩
def b1110 : Bucket HardinSingle.event := ⟨⟨13776335122,1,0,0⟩,[6195],by decide +kernel⟩
def b1111 : Bucket HardinSingle.event := ⟨⟨13776338946,2,0,0⟩,[3870,3895],by decide +kernel⟩
def b1112 : Bucket HardinSingle.event := ⟨⟨13776339219,1,0,0⟩,[3345],by decide +kernel⟩
def b1113 : Bucket HardinSingle.event := ⟨⟨13776339220,1,0,0⟩,[3995],by decide +kernel⟩
def b1114 : Bucket HardinSingle.event := ⟨⟨13777453057,1,0,0⟩,[3145],by decide +kernel⟩
def b1115 : Bucket HardinSingle.event := ⟨⟨13777453330,2,0,0⟩,[6145,6695],by decide +kernel⟩
def b1116 : Bucket HardinSingle.event := ⟨⟨13777453603,2,0,0⟩,[5945,6420],by decide +kernel⟩
def b1117 : Bucket HardinSingle.event := ⟨⟨13777457154,1,0,0⟩,[3815],by decide +kernel⟩
def b1118 : Bucket HardinSingle.event := ⟨⟨13777457427,2,0,0⟩,[3290,3390],by decide +kernel⟩
def b1119 : Bucket HardinSingle.event := ⟨⟨13777457428,1,0,0⟩,[3965],by decide +kernel⟩
def b1120 : Bucket HardinSingle.event := ⟨⟨13777457700,3,0,0⟩,[3190,3215,6190],by decide +kernel⟩
def b1121 : Bucket HardinSingle.event := ⟨⟨13777457701,4,0,0⟩,[3340,3865,3890,3990],by decide +kernel⟩
def b1122 : Bucket HardinSingle.event := ⟨⟨13777457973,5,0,0⟩,[3140,5940,6140,6415,6690],by decide +kernel⟩
def b1123 : Bucket HardinSingle.event := ⟨⟨13777457974,116,16,0⟩,[3135,3185,3210,3285,3335,3385,3810,3860,3885,3960,3985,5935,6135,6185,6410,6685],by decide +kernel⟩
def b1124 : Bucket HardinSingle.event := ⟨⟨14025752577,2,0,0⟩,[221,321],by decide +kernel⟩
def b1125 : Bucket HardinSingle.event := ⟨⟨14026870785,3,0,0⟩,[1021,1196,1271],by decide +kernel⟩
def b1126 : Bucket HardinSingle.event := ⟨⟨14026940417,2,0,0⟩,[421,471],by decide +kernel⟩
def b1127 : Bucket HardinSingle.event := ⟨⟨14026940707,1,0,0⟩,[571],by decide +kernel⟩
def b1128 : Bucket HardinSingle.event := ⟨⟨14027988993,2,0,0⟩,[946,1171],by decide +kernel⟩
def b1129 : Bucket HardinSingle.event := ⟨⟨14027989266,2,0,0⟩,[1096,1246],by decide +kernel⟩
def b1130 : Bucket HardinSingle.event := ⟨⟨14027989539,2,0,0⟩,[996,1146],by decide +kernel⟩
def b1131 : Bucket HardinSingle.event := ⟨⟨14028058625,3,0,0⟩,[271,296,346],by decide +kernel⟩
def b1132 : Bucket HardinSingle.event := ⟨⟨14028058898,1,0,0⟩,[1071],by decide +kernel⟩
def b1133 : Bucket HardinSingle.event := ⟨⟨14028058915,3,0,0⟩,[446,496,596],by decide +kernel⟩
def b1134 : Bucket HardinSingle.event := ⟨⟨14029176833,2,0,0⟩,[216,316],by decide +kernel⟩
def b1135 : Bucket HardinSingle.event := ⟨⟨14029177106,3,0,0⟩,[1016,1191,1266],by decide +kernel⟩
def b1136 : Bucket HardinSingle.event := ⟨⟨14029177123,3,0,0⟩,[416,466,566],by decide +kernel⟩
def b1137 : Bucket HardinSingle.event := ⟨⟨14029177379,6,0,0⟩,[941,991,1091,1141,1166,1241],by decide +kernel⟩
def b1138 : Bucket HardinSingle.event := ⟨⟨14029177396,7,0,0⟩,[266,291,341,441,491,591,1066],by decide +kernel⟩
def b1139i0 : List ℕ := [211,261,286,311,336,411,436,461,486,561,586,936,986,1011,1061,1086,1136,1161]
theorem b1139h0 : collect HardinSingle.event 14029177669 b1139i0=some (136,18,0) := by decide +kernel
def b1139i1 : List ℕ := [1186,1236,1261]
theorem b1139h1 : collect HardinSingle.event 14029177669 b1139i1=some (23,3,0) := by decide +kernel
def b1139 : Bucket HardinSingle.event := ⟨⟨14029177669,159,21,0⟩,b1139i0++b1139i1,(collect_append b1139i0 (b1139i1) b1139h0 b1139h1)⟩
def g11 : List (Bucket HardinSingle.event) := [b1082,b1083,b1084,b1085,b1086,b1087,b1088,b1089,b1090,b1091,b1092,b1093,b1094,b1095,b1096,b1097,b1098,b1099,b1100,b1101,b1102,b1103,b1104,b1105,b1106,b1107,b1108,b1109,b1110,b1111,b1112,b1113,b1114,b1115,b1116,b1117,b1118,b1119,b1120,b1121,b1122,b1123,b1124,b1125,b1126,b1127,b1128,b1129,b1130,b1131,b1132,b1133,b1134,b1135,b1136,b1137,b1138,b1139]
theorem hm11 : HardinMask.cover (g11.flatMap Bucket.ids) = 0x20000030000000000000084200000000000000000000000000000000000007000003800000020000010000018108404000006000003000000800000000000000000000000000000000842000000000210800000000000000000000000000000038c0001c00000e00210f000003800001c000006000007000000000000020000010000008000004000002000001000000800000c000002000001000000800000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000063000031800038c0000c200006000003000003800000c00000e000007000001800000c00000e0000030000000000000000000000000080000040000020000010000008000006000003000001000000c0000060000030000010000008000004000002000001000000800000400000200000100000080000040842100421080000000000000084210042108000000010842000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000842c000006002109000001800842c0000060000000010840008420000000002108000000c60000e3000021000018c0001c60000e300006300003080000840000c200006100001c00001e000006000003800003c00001e000006000007000001000000c00000e0000030000038000018000004000003000003800000c00000e00000700000300000180000040000060000030000018000004000006000001000001800000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000842200421100000080108440084200042110000008010844008422000001002108801084000000000421000000080000040000020000010000008000004000002000001000000800000400000200000000000000108400084200000000000000010840008420004210002108000000000000000421000210800108400084200000000021080021080010840008420004210002108001084000000000000000 := by decide +kernel
theorem hl11 : (g11.flatMap Bucket.ids).length = 403 := by decide +kernel
end HardinVerified
namespace HardinVerified
open HistAudit
def b1140i0 : List ℕ := [3406,3456,3481,3506,3531,3606,3631,3656,3681,3756,3781,3806,3856,3881,3931,3956,3981,4281]
theorem b1140h0 : collect HardinSingle.event 14029247318 b1140i0=some (18,0,0) := by decide +kernel
def b1140i1 : List ℕ := [4306,4331,4381,4406]
theorem b1140h1 : collect HardinSingle.event 14029247318 b1140i1=some (4,0,0) := by decide +kernel
def b1140 : Bucket HardinSingle.event := ⟨⟨14029247318,22,0,0⟩,b1140i0++b1140i1,(collect_append b1140i0 (b1140i1) b1140h0 b1140h1)⟩
def b1141i0 : List ℕ := [5031,5081,5106,5131,5156,5231,5256,5281,5306,5381,5406,5431,5481,5506,5556,5631,5681,5706]
theorem b1141h0 : collect HardinSingle.event 14030296150 b1141i0=some (18,0,0) := by decide +kernel
def b1141i1 : List ℕ := [5756,5781,6031,6081,6106,6231,6281,6306,6331,6381,6431,6456,6481,6556,6581,6631,6656,6706]
theorem b1141h1 : collect HardinSingle.event 14030296150 b1141i1=some (18,0,0) := by decide +kernel
def b1141i2 : List ℕ := [6731,6756,6781,6806,6831]
theorem b1141h2 : collect HardinSingle.event 14030296150 b1141i2=some (5,0,0) := by decide +kernel
def b1141 : Bucket HardinSingle.event := ⟨⟨14030296150,41,0,0⟩,b1141i0++b1141i1++b1141i2,(collect_append b1141i0 (b1141i1++b1141i2) b1141h0 (collect_append b1141i1 (b1141i2) b1141h1 b1141h2))⟩
def b1142 : Bucket HardinSingle.event := ⟨⟨14042529793,3,0,0⟩,[1295,1420,1845],by decide +kernel⟩
def b1143 : Bucket HardinSingle.event := ⟨⟨14042603521,1,0,0⟩,[2720],by decide +kernel⟩
def b1144 : Bucket HardinSingle.event := ⟨⟨14043648001,5,0,0⟩,[6045,6570,6595,6820,6845],by decide +kernel⟩
def b1145 : Bucket HardinSingle.event := ⟨⟨14043721729,4,0,0⟩,[1595,1645,2020,2045],by decide +kernel⟩
def b1146 : Bucket HardinSingle.event := ⟨⟨14043721747,1,0,0⟩,[2820],by decide +kernel⟩
def b1147 : Bucket HardinSingle.event := ⟨⟨14043722020,1,0,0⟩,[1795],by decide +kernel⟩
def b1148 : Bucket HardinSingle.event := ⟨⟨14044766209,3,0,0⟩,[5845,6520,6545],by decide +kernel⟩
def b1149 : Bucket HardinSingle.event := ⟨⟨14044766482,3,0,0⟩,[6345,6770,6795],by decide +kernel⟩
def b1150 : Bucket HardinSingle.event := ⟨⟨14044766755,2,0,0⟩,[6020,6495],by decide +kernel⟩
def b1151 : Bucket HardinSingle.event := ⟨⟨14044839937,5,0,0⟩,[1370,1395,1445,1920,1945],by decide +kernel⟩
def b1152 : Bucket HardinSingle.event := ⟨⟨14044839955,2,0,0⟩,[2745,2770],by decide +kernel⟩
def b1153 : Bucket HardinSingle.event := ⟨⟨14044840210,2,0,0⟩,[6120,6670],by decide +kernel⟩
def b1154 : Bucket HardinSingle.event := ⟨⟨14044840228,5,0,0⟩,[1620,1670,1820,2070,2845],by decide +kernel⟩
def b1155 : Bucket HardinSingle.event := ⟨⟨14045884417,1,0,0⟩,[5820],by decide +kernel⟩
def b1156 : Bucket HardinSingle.event := ⟨⟨14045884690,2,0,0⟩,[6320,6745],by decide +kernel⟩
def b1157 : Bucket HardinSingle.event := ⟨⟨14045884963,2,0,0⟩,[5995,6470],by decide +kernel⟩
def b1158 : Bucket HardinSingle.event := ⟨⟨14045958145,3,0,0⟩,[1290,1415,1840],by decide +kernel⟩
def b1159 : Bucket HardinSingle.event := ⟨⟨14045958163,1,0,0⟩,[2715],by decide +kernel⟩
def b1160 : Bucket HardinSingle.event := ⟨⟨14045958418,5,0,0⟩,[6040,6565,6590,6815,6840],by decide +kernel⟩
def b1161 : Bucket HardinSingle.event := ⟨⟨14045958436,6,0,0⟩,[1590,1640,1790,2015,2040,2815],by decide +kernel⟩
def b1162 : Bucket HardinSingle.event := ⟨⟨14045958691,9,0,0⟩,[5840,5865,6015,6340,6490,6515,6540,6765,6790],by decide +kernel⟩
def b1163 : Bucket HardinSingle.event := ⟨⟨14045958709,14,0,0⟩,[1365,1390,1440,1615,1665,1815,1915,1940,2065,2740,2765,2840,6115,6665],by decide +kernel⟩
def b1164 : Bucket HardinSingle.event := ⟨⟨14045958964,5,0,0⟩,[5815,5990,6315,6465,6740],by decide +kernel⟩
def b1165i0 : List ℕ := [1285,1360,1385,1410,1435,1585,1610,1635,1660,1785,1810,1835,1910,1935,2010,2035,2060,2710]
theorem b1165h0 : collect HardinSingle.event 14045958982 b1165i0=some (141,18,0) := by decide +kernel
def b1165i1 : List ℕ := [2735,2760,2810,2835,5810,5835,5860,5985,6010,6035,6110,6310,6335,6460,6485,6510,6535,6560]
theorem b1165h1 : collect HardinSingle.event 14045958982 b1165i1=some (130,18,0) := by decide +kernel
def b1165i2 : List ℕ := [6585,6660,6735,6760,6785,6810,6835]
theorem b1165h2 : collect HardinSingle.event 14045958982 b1165i2=some (52,7,0) := by decide +kernel
def b1165 : Bucket HardinSingle.event := ⟨⟨14045958982,323,43,0⟩,b1165i0++b1165i1++b1165i2,(collect_append b1165i0 (b1165i1++b1165i2) b1165h0 (collect_append b1165i1 (b1165i2) b1165h1 b1165h2))⟩
def b1166 : Bucket HardinSingle.event := ⟨⟨14311034881,3,0,0⟩,[3421,3521,3821],by decide +kernel⟩
def b1167 : Bucket HardinSingle.event := ⟨⟨14311104530,1,0,0⟩,[4296],by decide +kernel⟩
def b1168 : Bucket HardinSingle.event := ⟨⟨14312153089,5,0,0⟩,[2096,3271,3296,3371,3396],by decide +kernel⟩
def b1169 : Bucket HardinSingle.event := ⟨⟨14312153379,1,0,0⟩,[2871],by decide +kernel⟩
def b1170 : Bucket HardinSingle.event := ⟨⟨14312222738,4,0,0⟩,[3621,3671,3946,3971],by decide +kernel⟩
def b1171 : Bucket HardinSingle.event := ⟨⟨14312222755,1,0,0⟩,[4396],by decide +kernel⟩
def b1172 : Bucket HardinSingle.event := ⟨⟨14312223011,1,0,0⟩,[2271],by decide +kernel⟩
def b1173 : Bucket HardinSingle.event := ⟨⟨14312223028,1,0,0⟩,[3771],by decide +kernel⟩
def b1174 : Bucket HardinSingle.event := ⟨⟨14313271297,5,0,0⟩,[1471,1971,3171,3196,3221],by decide +kernel⟩
def b1175 : Bucket HardinSingle.event := ⟨⟨14313271570,3,0,0⟩,[5196,6171,6196],by decide +kernel⟩
def b1176 : Bucket HardinSingle.event := ⟨⟨14313271587,2,0,0⟩,[2496,3071],by decide +kernel⟩
def b1177 : Bucket HardinSingle.event := ⟨⟨14313271843,2,0,0⟩,[4746,5596],by decide +kernel⟩
def b1178 : Bucket HardinSingle.event := ⟨⟨14313271860,3,0,0⟩,[1696,2646,5346],by decide +kernel⟩
def b1179 : Bucket HardinSingle.event := ⟨⟨14313340946,5,0,0⟩,[3471,3496,3546,3871,3896],by decide +kernel⟩
def b1180 : Bucket HardinSingle.event := ⟨⟨14313340963,2,0,0⟩,[4321,4346],by decide +kernel⟩
def b1181 : Bucket HardinSingle.event := ⟨⟨14313341219,4,0,0⟩,[2146,2196,2921,3346],by decide +kernel⟩
def b1182 : Bucket HardinSingle.event := ⟨⟨14313341236,6,0,0⟩,[2296,3646,3696,3796,3996,4421],by decide +kernel⟩
def b1183 : Bucket HardinSingle.event := ⟨⟨14314389505,3,0,0⟩,[1321,1871,3146],by decide +kernel⟩
def b1184 : Bucket HardinSingle.event := ⟨⟨14314389778,5,0,0⟩,[5071,6071,6146,6621,6696],by decide +kernel⟩
def b1185 : Bucket HardinSingle.event := ⟨⟨14314390051,9,0,0⟩,[4671,4721,4921,5546,5746,5896,5946,6371,6421],by decide +kernel⟩
def b1186 : Bucket HardinSingle.event := ⟨⟨14314390324,5,0,0⟩,[4596,4821,5471,5671,6271],by decide +kernel⟩
def b1187 : Bucket HardinSingle.event := ⟨⟨14314459154,3,0,0⟩,[3416,3516,3816],by decide +kernel⟩
def b1188 : Bucket HardinSingle.event := ⟨⟨14314459171,1,0,0⟩,[4291],by decide +kernel⟩
def b1189 : Bucket HardinSingle.event := ⟨⟨14314459427,7,0,0⟩,[2091,2166,2866,3266,3291,3366,3391],by decide +kernel⟩
def b1190 : Bucket HardinSingle.event := ⟨⟨14314459444,7,0,0⟩,[2266,3616,3666,3766,3941,3966,4391],by decide +kernel⟩
def b1191 : Bucket HardinSingle.event := ⟨⟨14314459700,16,0,0⟩,[1466,1491,1691,1966,2491,2641,3066,3166,3191,3216,4741,5191,5341,5591,6166,6191],by decide +kernel⟩
def b1192 : Bucket HardinSingle.event := ⟨⟨14314459717,17,0,0⟩,[2141,2191,2291,2916,3341,3466,3491,3541,3641,3691,3791,3866,3891,3991,4316,4341,4416],by decide +kernel⟩
def b1193i0 : List ℕ := [1316,1866,3141,4591,4666,4716,4816,4916,5066,5466,5541,5666,5741,5891,5941,6066,6141,6266]
theorem b1193h0 : collect HardinSingle.event 14314459973 b1193i0=some (18,0,0) := by decide +kernel
def b1193i1 : List ℕ := [6366,6416,6616,6691]
theorem b1193h1 : collect HardinSingle.event 14314459973 b1193i1=some (4,0,0) := by decide +kernel
def b1193 : Bucket HardinSingle.event := ⟨⟨14314459973,22,0,0⟩,b1193i0++b1193i1,(collect_append b1193i0 (b1193i1) b1193h0 b1193h1)⟩
def b1194i0 : List ℕ := [1311,1461,1486,1686,1861,1961,2086,2136,2161,2186,2261,2286,2486,2636,2861,2911,3061,3136]
theorem b1194h0 : collect HardinSingle.event 14314459990 b1194i0=some (130,18,0) := by decide +kernel
def b1194i1 : List ℕ := [3161,3186,3211,3261,3286,3336,3361,3386,3411,3461,3486,3511,3536,3611,3636,3661,3686,3761]
theorem b1194h1 : collect HardinSingle.event 14314459990 b1194i1=some (132,18,0) := by decide +kernel
def b1194i2 : List ℕ := [3786,3811,3861,3886,3936,3961,3986,4286,4311,4336,4386,4411,4586,4661,4711,4736,4811,4911]
theorem b1194h2 : collect HardinSingle.event 14314459990 b1194i2=some (117,18,0) := by decide +kernel
def b1194i3 : List ℕ := [5061,5186,5336,5461,5536,5586,5661,5736,5886,5936,6061,6136,6161,6186,6261,6361,6411,6611]
theorem b1194h3 : collect HardinSingle.event 14314459990 b1194i3=some (115,18,0) := by decide +kernel
def b1194i4 : List ℕ := [6686]
theorem b1194h4 : collect HardinSingle.event 14314459990 b1194i4=some (7,1,0) := by decide +kernel
def b1194 : Bucket HardinSingle.event := ⟨⟨14314459990,501,73,0⟩,b1194i0++b1194i1++b1194i2++b1194i3++b1194i4,(collect_append b1194i0 (b1194i1++b1194i2++b1194i3++b1194i4) b1194h0 (collect_append b1194i1 (b1194i2++b1194i3++b1194i4) b1194h1 (collect_append b1194i2 (b1194i3++b1194i4) b1194h2 (collect_append b1194i3 (b1194i4) b1194h3 b1194h4))))⟩
def b1195 : Bucket HardinSingle.event := ⟨⟨17183015425,2,0,0⟩,[824,924],by decide +kernel⟩
def g12 : List (Bucket HardinSingle.event) := [b1140,b1141,b1142,b1143,b1144,b1145,b1146,b1147,b1148,b1149,b1150,b1151,b1152,b1153,b1154,b1155,b1156,b1157,b1158,b1159,b1160,b1161,b1162,b1163,b1164,b1165,b1166,b1167,b1168,b1169,b1170,b1171,b1172,b1173,b1174,b1175,b1176,b1177,b1178,b1179,b1180,b1181,b1182,b1183,b1184,b1185,b1186,b1187,b1188,b1189,b1190,b1191,b1192,b1193,b1194,b1195]
theorem hm12 : HardinMask.cover (g12.flatMap Bucket.ids) = 0x21088010844008422004211002108800000401084000421100000080210800084220042110021080010840008422004211000000802108000000200842000210880108440000020084200000008000000010840008420004210001084400000200842000210880108400084200000000042100000000010840000210002108001084000000200000100421000000040000020084200000008000000010840000001004210000000400000200842000000080000040000020000000042100000004000002000001000000800000001084000000100000080000040000020084200000008000000000000000000000000002108000000000000000000000210800000000000000042100021080000000008420000000000000001084000000000000000000000000000000000000000021084010842000000004210802108401084200000000000000000000000000000000000000000000000000000000000000000000001084200842100421080000000108420084210000000021084010842008421000000000000001084200842100421080210840000000000000042108021084010842008421000000002108401084000842000421000000000108400084200000000021080010840008420004210000000000000000842000000000000000000000000000000000021080000000008420002108001084000000000421000210800108400000000000000042100000000000000000000000000000000001084000000000000000000000000000000000000000000000010840008420000000000000001084000042000421000000000108400042100021080010840000000008420002108001084000000000842000210800108400084200000000000000000000010840004210002108001084000842000000000000000000000008400084200021080010840008420004210000000002108000842000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
theorem hl12 : (g12.flatMap Bucket.ids).length = 410 := by decide +kernel
end HardinVerified
namespace HardinVerified
open HistAudit
def b1196 : Bucket HardinSingle.event := ⟨⟨17184064257,2,0,0⟩,[819,919],by decide +kernel⟩
def b1197 : Bucket HardinSingle.event := ⟨⟨17184064513,11,2,0⟩,[814,914],by decide +kernel⟩
def b1198 : Bucket HardinSingle.event := ⟨⟨17185113345,3,0,0⟩,[4159,4259,4534],by decide +kernel⟩
def b1199 : Bucket HardinSingle.event := ⟨⟨17450402049,1,0,0⟩,[1099],by decide +kernel⟩
def b1200 : Bucket HardinSingle.event := ⟨⟨17450402305,1,0,0⟩,[1149],by decide +kernel⟩
def b1201 : Bucket HardinSingle.event := ⟨⟨17451516161,1,0,0⟩,[1074],by decide +kernel⟩
def b1202 : Bucket HardinSingle.event := ⟨⟨17451516433,2,0,0⟩,[449,599],by decide +kernel⟩
def b1203 : Bucket HardinSingle.event := ⟨⟨17452564993,2,0,0⟩,[1094,1144],by decide +kernel⟩
def b1204 : Bucket HardinSingle.event := ⟨⟨17452565265,3,0,0⟩,[444,594,1069],by decide +kernel⟩
def b1205 : Bucket HardinSingle.event := ⟨⟨17452565521,33,5,0⟩,[439,589,1064,1089,1139],by decide +kernel⟩
def b1206 : Bucket HardinSingle.event := ⟨⟨17453614353,7,0,0⟩,[5259,5409,5559,5634,5684,5759,5784],by decide +kernel⟩
def b1207 : Bucket HardinSingle.event := ⟨⟨17453679905,3,0,0⟩,[3634,3784,4409],by decide +kernel⟩
def b1208 : Bucket HardinSingle.event := ⟨⟨17470465315,1,0,0⟩,[3984],by decide +kernel⟩
def b1209 : Bucket HardinSingle.event := ⟨⟨17718902785,1,0,0⟩,[374],by decide +kernel⟩
def b1210 : Bucket HardinSingle.event := ⟨⟨17718903313,1,0,0⟩,[524],by decide +kernel⟩
def b1211 : Bucket HardinSingle.event := ⟨⟨17719951873,1,0,0⟩,[1124],by decide +kernel⟩
def b1212 : Bucket HardinSingle.event := ⟨⟨17720017169,1,0,0⟩,[724],by decide +kernel⟩
def b1213 : Bucket HardinSingle.event := ⟨⟨17720017441,1,0,0⟩,[874],by decide +kernel⟩
def b1214 : Bucket HardinSingle.event := ⟨⟨17721066001,2,0,0⟩,[369,519],by decide +kernel⟩
def b1215 : Bucket HardinSingle.event := ⟨⟨17721066257,2,0,0⟩,[1044,1119],by decide +kernel⟩
def b1216 : Bucket HardinSingle.event := ⟨⟨17721066273,2,0,0⟩,[719,869],by decide +kernel⟩
def b1217 : Bucket HardinSingle.event := ⟨⟨17721066529,41,6,0⟩,[364,514,714,864,1039,1114],by decide +kernel⟩
def b1218 : Bucket HardinSingle.event := ⟨⟨17722115361,5,0,0⟩,[5184,5334,5534,5659,5734],by decide +kernel⟩
def b1219 : Bucket HardinSingle.event := ⟨⟨17722180913,6,0,0⟩,[3559,3709,4059,4209,4359,4484],by decide +kernel⟩
def b1220 : Bucket HardinSingle.event := ⟨⟨17734565889,1,0,0⟩,[1199],by decide +kernel⟩
def b1221 : Bucket HardinSingle.event := ⟨⟨17736798209,1,0,0⟩,[299],by decide +kernel⟩
def b1222 : Bucket HardinSingle.event := ⟨⟨17736798754,1,0,0⟩,[499],by decide +kernel⟩
def b1223 : Bucket HardinSingle.event := ⟨⟨17737847041,1,0,0⟩,[1194],by decide +kernel⟩
def b1224 : Bucket HardinSingle.event := ⟨⟨17737847297,1,0,0⟩,[1244],by decide +kernel⟩
def b1225 : Bucket HardinSingle.event := ⟨⟨17737847586,2,0,0⟩,[294,494],by decide +kernel⟩
def b1226 : Bucket HardinSingle.event := ⟨⟨17737847842,30,4,0⟩,[289,489,1189,1239],by decide +kernel⟩
def b1227 : Bucket HardinSingle.event := ⟨⟨17738896674,4,0,0⟩,[6109,6334,6459,6484],by decide +kernel⟩
def b1228 : Bucket HardinSingle.event := ⟨⟨17738962226,2,0,0⟩,[5109,5309],by decide +kernel⟩
def b1229 : Bucket HardinSingle.event := ⟨⟨17738966323,5,0,0⟩,[3484,3684,3884,3934,4334],by decide +kernel⟩
def b1230 : Bucket HardinSingle.event := ⟨⟨17751343105,1,0,0⟩,[1274],by decide +kernel⟩
def b1231 : Bucket HardinSingle.event := ⟨⟨17752461313,1,0,0⟩,[649],by decide +kernel⟩
def b1232 : Bucket HardinSingle.event := ⟨⟨17753510145,1,0,0⟩,[1224],by decide +kernel⟩
def b1233 : Bucket HardinSingle.event := ⟨⟨17753579521,1,0,0⟩,[349],by decide +kernel⟩
def b1234 : Bucket HardinSingle.event := ⟨⟨17753579794,1,0,0⟩,[774],by decide +kernel⟩
def b1235 : Bucket HardinSingle.event := ⟨⟨17754628353,1,0,0⟩,[1269],by decide +kernel⟩
def b1236 : Bucket HardinSingle.event := ⟨⟨17754628626,1,0,0⟩,[644],by decide +kernel⟩
def b1237 : Bucket HardinSingle.event := ⟨⟨17754628882,1,0,0⟩,[1219],by decide +kernel⟩
def b1238 : Bucket HardinSingle.event := ⟨⟨17754628899,2,0,0⟩,[344,769],by decide +kernel⟩
def b1239 : Bucket HardinSingle.event := ⟨⟨17754629155,38,5,0⟩,[339,639,764,1214,1264],by decide +kernel⟩
def b1240 : Bucket HardinSingle.event := ⟨⟨17755677987,4,0,0⟩,[6184,6409,6659,6784],by decide +kernel⟩
def b1241 : Bucket HardinSingle.event := ⟨⟨17755747636,4,0,0⟩,[3534,3909,4109,5159],by decide +kernel⟩
def b1242 : Bucket HardinSingle.event := ⟨⟨17987404049,1,0,0⟩,[799],by decide +kernel⟩
def b1243 : Bucket HardinSingle.event := ⟨⟨17987404321,1,0,0⟩,[899],by decide +kernel⟩
def b1244 : Bucket HardinSingle.event := ⟨⟨17988452881,2,0,0⟩,[399,549],by decide +kernel⟩
def b1245 : Bucket HardinSingle.event := ⟨⟨17989567009,2,0,0⟩,[794,894],by decide +kernel⟩
def b1246 : Bucket HardinSingle.event := ⟨⟨17989567265,3,0,0⟩,[394,544,694],by decide +kernel⟩
def b1247 : Bucket HardinSingle.event := ⟨⟨17989567537,33,5,0⟩,[389,539,689,789,889],by decide +kernel⟩
def b1248 : Bucket HardinSingle.event := ⟨⟨17990616369,3,0,0⟩,[5209,5359,5609],by decide +kernel⟩
def b1249 : Bucket HardinSingle.event := ⟨⟨17990681921,7,0,0⟩,[3584,3734,4034,4134,4234,4459,4509],by decide +kernel⟩
def b1250 : Bucket HardinSingle.event := ⟨⟨18003066881,1,0,0⟩,[1024],by decide +kernel⟩
def b1251 : Bucket HardinSingle.event := ⟨⟨18004115985,1,0,0⟩,[999],by decide +kernel⟩
def b1252 : Bucket HardinSingle.event := ⟨⟨18004185089,1,0,0⟩,[424],by decide +kernel⟩
def b1253 : Bucket HardinSingle.event := ⟨⟨18004185634,1,0,0⟩,[574],by decide +kernel⟩
def b1254 : Bucket HardinSingle.event := ⟨⟨18006348049,1,0,0⟩,[1019],by decide +kernel⟩
def b1255 : Bucket HardinSingle.event := ⟨⟨18006348305,2,0,0⟩,[944,994],by decide +kernel⟩
def b1256 : Bucket HardinSingle.event := ⟨⟨18006348322,2,0,0⟩,[419,569],by decide +kernel⟩
def b1257 : Bucket HardinSingle.event := ⟨⟨18006348578,1,0,0⟩,[269],by decide +kernel⟩
def b1258 : Bucket HardinSingle.event := ⟨⟨18006348850,46,6,0⟩,[264,414,564,939,989,1014],by decide +kernel⟩
def b1259 : Bucket HardinSingle.event := ⟨⟨18007397682,5,0,0⟩,[6084,6234,6284,6384,6434],by decide +kernel⟩
def b1260 : Bucket HardinSingle.event := ⟨⟨18007463234,7,0,0⟩,[5084,5234,5384,5434,5484,5509,5709],by decide +kernel⟩
def b1261 : Bucket HardinSingle.event := ⟨⟨18007467331,7,0,0⟩,[3459,3609,3759,3859,3959,4309,4384],by decide +kernel⟩
def b1262 : Bucket HardinSingle.event := ⟨⟨18018729985,2,0,0⟩,[224,324],by decide +kernel⟩
def b1263 : Bucket HardinSingle.event := ⟨⟨18019848193,2,0,0⟩,[674,749],by decide +kernel⟩
def b1264 : Bucket HardinSingle.event := ⟨⟨18020892673,1,0,0⟩,[1174],by decide +kernel⟩
def b1265 : Bucket HardinSingle.event := ⟨⟨18020966401,1,0,0⟩,[474],by decide +kernel⟩
def b1266 : Bucket HardinSingle.event := ⟨⟨18020966674,1,0,0⟩,[849],by decide +kernel⟩
def b1267 : Bucket HardinSingle.event := ⟨⟨18022010881,2,0,0⟩,[249,624],by decide +kernel⟩
def b1268 : Bucket HardinSingle.event := ⟨⟨18022011409,1,0,0⟩,[974],by decide +kernel⟩
def b1269 : Bucket HardinSingle.event := ⟨⟨18023129089,2,0,0⟩,[219,319],by decide +kernel⟩
def b1270 : Bucket HardinSingle.event := ⟨⟨18023129362,2,0,0⟩,[669,744],by decide +kernel⟩
def b1271 : Bucket HardinSingle.event := ⟨⟨18023129617,1,0,0⟩,[1169],by decide +kernel⟩
def b1272 : Bucket HardinSingle.event := ⟨⟨18023129635,2,0,0⟩,[469,844],by decide +kernel⟩
def b1273 : Bucket HardinSingle.event := ⟨⟨18023129890,3,0,0⟩,[244,619,969],by decide +kernel⟩
def b1274 : Bucket HardinSingle.event := ⟨⟨18023130163,80,10,0⟩,[214,239,314,464,614,664,739,839,964,1164],by decide +kernel⟩
def b1275 : Bucket HardinSingle.event := ⟨⟨18024178995,9,0,0⟩,[6059,6159,6259,6359,6559,6684,6734,6759,6834],by decide +kernel⟩
def b1276 : Bucket HardinSingle.event := ⟨⟨18024244547,6,0,0⟩,[5059,5459,6034,6134,6309,6584],by decide +kernel⟩
def b1277 : Bucket HardinSingle.event := ⟨⟨18024248644,14,0,0⟩,[3409,3434,3509,3659,3809,3834,4009,4084,4184,4284,4434,5034,5134,5284],by decide +kernel⟩
def b1278 : Bucket HardinSingle.event := ⟨⟨18040960308,5,0,0⟩,[6209,6609,6634,6709,6809],by decide +kernel⟩
def b1279 : Bucket HardinSingle.event := ⟨⟨18256953889,2,0,0⟩,[823,923],by decide +kernel⟩
def b1280 : Bucket HardinSingle.event := ⟨⟨18258068273,2,0,0⟩,[818,918],by decide +kernel⟩
def b1281 : Bucket HardinSingle.event := ⟨⟨18258068545,11,2,0⟩,[813,913],by decide +kernel⟩
def b1282 : Bucket HardinSingle.event := ⟨⟨18259182929,3,0,0⟩,[4158,4258,4533],by decide +kernel⟩
def b1283 : Bucket HardinSingle.event := ⟨⟨18272616721,1,0,0⟩,[1098],by decide +kernel⟩
def b1284 : Bucket HardinSingle.event := ⟨⟨18272616993,1,0,0⟩,[1148],by decide +kernel⟩
def b1285 : Bucket HardinSingle.event := ⟨⟨18273734929,1,0,0⟩,[1073],by decide +kernel⟩
def b1286 : Bucket HardinSingle.event := ⟨⟨18273735202,2,0,0⟩,[448,598],by decide +kernel⟩
def b1287 : Bucket HardinSingle.event := ⟨⟨18274849313,2,0,0⟩,[1093,1143],by decide +kernel⟩
def b1288 : Bucket HardinSingle.event := ⟨⟨18274849586,3,0,0⟩,[443,593,1068],by decide +kernel⟩
def b1289 : Bucket HardinSingle.event := ⟨⟨18274849858,33,5,0⟩,[438,588,1063,1088,1138],by decide +kernel⟩
def b1290 : Bucket HardinSingle.event := ⟨⟨18275964242,7,0,0⟩,[5258,5408,5558,5633,5683,5758,5783],by decide +kernel⟩
def b1291 : Bucket HardinSingle.event := ⟨⟨18275968339,4,0,0⟩,[3633,3783,3983,4408],by decide +kernel⟩
def b1292 : Bucket HardinSingle.event := ⟨⟨18288279553,2,0,0⟩,[1198,1273],by decide +kernel⟩
def b1293 : Bucket HardinSingle.event := ⟨⟨18289393937,1,0,0⟩,[1248],by decide +kernel⟩
def b1294 : Bucket HardinSingle.event := ⟨⟨18289397761,2,0,0⟩,[373,648],by decide +kernel⟩
def b1295 : Bucket HardinSingle.event := ⟨⟨18289398306,1,0,0⟩,[523],by decide +kernel⟩
def g13 : List (Bucket HardinSingle.event) := [b1196,b1197,b1198,b1199,b1200,b1201,b1202,b1203,b1204,b1205,b1206,b1207,b1208,b1209,b1210,b1211,b1212,b1213,b1214,b1215,b1216,b1217,b1218,b1219,b1220,b1221,b1222,b1223,b1224,b1225,b1226,b1227,b1228,b1229,b1230,b1231,b1232,b1233,b1234,b1235,b1236,b1237,b1238,b1239,b1240,b1241,b1242,b1243,b1244,b1245,b1246,b1247,b1248,b1249,b1250,b1251,b1252,b1253,b1254,b1255,b1256,b1257,b1258,b1259,b1260,b1261,b1262,b1263,b1264,b1265,b1266,b1267,b1268,b1269,b1270,b1271,b1272,b1273,b1274,b1275,b1276,b1277,b1278,b1279,b1280,b1281,b1282,b1283,b1284,b1285,b1286,b1287,b1288,b1289,b1290,b1291,b1292,b1293,b1294,b1295]
theorem hm13 : HardinMask.cover (g13.flatMap Bucket.ids) = 0x40000020000010000008000004000002000001000000800000400000200000100000080000000000000000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000000000000000000000000000000000000000000000000000000000001800000c0000040000020000018000008000006000002000000000000c00000400000200000100000080000040000030000010000008000004000002000001000000c000004000002000001000000800000400000200000100000080000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000200000100000080000040000030000010000008000004000002000001000000c000004000002000001000000c0000040000020000010000008000004000002000001800000800000400000200000100000080000040000020000018000008000004000002000001000000800000600000200000100000080000040000020000010000008000004000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006210001108001084000c42000421000318c001084000c63000631800010800108400084200042100001080008c600084200042100021080008c600084200042100021080010840000420004210003108001084000c630004210002108001884000842000421000318c0010840008420006210002108001084000842000021000210800108400000000000000000000000000000000000000000000000000000 := by decide +kernel
theorem hl13 : (g13.flatMap Bucket.ids).length = 270 := by decide +kernel
end HardinVerified
namespace HardinVerified
open HistAudit
def b1296 : Bucket HardinSingle.event := ⟨⟨18290512145,2,0,0⟩,[1048,1223],by decide +kernel⟩
def b1297 : Bucket HardinSingle.event := ⟨⟨18290512417,1,0,0⟩,[1123],by decide +kernel⟩
def b1298 : Bucket HardinSingle.event := ⟨⟨18290515969,2,0,0⟩,[298,348],by decide +kernel⟩
def b1299 : Bucket HardinSingle.event := ⟨⟨18290516242,2,0,0⟩,[723,773],by decide +kernel⟩
def b1300 : Bucket HardinSingle.event := ⟨⟨18290516515,2,0,0⟩,[498,873],by decide +kernel⟩
def b1301 : Bucket HardinSingle.event := ⟨⟨18291630353,2,0,0⟩,[1193,1268],by decide +kernel⟩
def b1302 : Bucket HardinSingle.event := ⟨⟨18291630625,1,0,0⟩,[1243],by decide +kernel⟩
def b1303 : Bucket HardinSingle.event := ⟨⟨18291630626,3,0,0⟩,[368,518,643],by decide +kernel⟩
def b1304 : Bucket HardinSingle.event := ⟨⟨18291630898,3,0,0⟩,[1043,1118,1218],by decide +kernel⟩
def b1305 : Bucket HardinSingle.event := ⟨⟨18291630899,6,0,0⟩,[293,343,493,718,768,868],by decide +kernel⟩
def b1306 : Bucket HardinSingle.event := ⟨⟨18291631171,109,15,0⟩,[288,338,363,488,513,638,713,763,863,1038,1113,1188,1213,1238,1263],by decide +kernel⟩
def b1307 : Bucket HardinSingle.event := ⟨⟨18292745555,14,0,0⟩,[5183,5333,5533,5583,5658,5733,6108,6183,6333,6408,6458,6483,6658,6783],by decide +kernel⟩
def b1308 : Bucket HardinSingle.event := ⟨⟨18292749652,17,0,0⟩,[3483,3533,3558,3683,3708,3883,3908,3933,4058,4108,4208,4333,4358,4483,5108,5158,5308],by decide +kernel⟩
def b1309 : Bucket HardinSingle.event := ⟨⟨18303942657,2,0,0⟩,[223,323],by decide +kernel⟩
def b1310 : Bucket HardinSingle.event := ⟨⟨18305060865,3,0,0⟩,[673,748,1023],by decide +kernel⟩
def b1311 : Bucket HardinSingle.event := ⟨⟨18306174977,2,0,0⟩,[948,1173],by decide +kernel⟩
def b1312 : Bucket HardinSingle.event := ⟨⟨18306175522,1,0,0⟩,[998],by decide +kernel⟩
def b1313 : Bucket HardinSingle.event := ⟨⟨18306179073,2,0,0⟩,[423,473],by decide +kernel⟩
def b1314 : Bucket HardinSingle.event := ⟨⟨18306179346,2,0,0⟩,[798,848],by decide +kernel⟩
def b1315 : Bucket HardinSingle.event := ⟨⟨18306179619,2,0,0⟩,[573,898],by decide +kernel⟩
def b1316 : Bucket HardinSingle.event := ⟨⟨18307293185,3,0,0⟩,[248,273,623],by decide +kernel⟩
def b1317 : Bucket HardinSingle.event := ⟨⟨18307293458,1,0,0⟩,[698],by decide +kernel⟩
def b1318 : Bucket HardinSingle.event := ⟨⟨18307293730,3,0,0⟩,[398,548,973],by decide +kernel⟩
def b1319 : Bucket HardinSingle.event := ⟨⟨18308411393,2,0,0⟩,[218,318],by decide +kernel⟩
def b1320 : Bucket HardinSingle.event := ⟨⟨18308411666,3,0,0⟩,[668,743,1018],by decide +kernel⟩
def b1321 : Bucket HardinSingle.event := ⟨⟨18308411938,3,0,0⟩,[943,993,1168],by decide +kernel⟩
def b1322 : Bucket HardinSingle.event := ⟨⟨18308411939,6,0,0⟩,[418,468,568,793,843,893],by decide +kernel⟩
def b1323 : Bucket HardinSingle.event := ⟨⟨18308412211,7,0,0⟩,[243,268,393,543,618,693,968],by decide +kernel⟩
def b1324i0 : List ℕ := [213,238,263,313,388,413,463,538,563,613,663,688,738,788,838,888,938,963]
theorem b1324h0 : collect HardinSingle.event 18308412484 b1324i0=some (136,18,0) := by decide +kernel
def b1324i1 : List ℕ := [988,1013,1163]
theorem b1324h1 : collect HardinSingle.event 18308412484 b1324i1=some (23,3,0) := by decide +kernel
def b1324 : Bucket HardinSingle.event := ⟨⟨18308412484,159,21,0⟩,b1324i0++b1324i1,(collect_append b1324i0 (b1324i1) b1324h0 b1324h1)⟩
def b1325i0 : List ℕ := [5208,5358,5608,6058,6083,6158,6208,6233,6258,6283,6358,6383,6433,6558,6608,6633,6683,6708]
theorem b1325h0 : collect HardinSingle.event 18309526868 b1325i0=some (18,0,0) := by decide +kernel
def b1325i1 : List ℕ := [6733,6758,6808,6833]
theorem b1325h1 : collect HardinSingle.event 18309526868 b1325i1=some (4,0,0) := by decide +kernel
def b1325 : Bucket HardinSingle.event := ⟨⟨18309526868,22,0,0⟩,b1325i0++b1325i1,(collect_append b1325i0 (b1325i1) b1325h0 b1325h1)⟩
def b1326i0 : List ℕ := [3408,3433,3458,3508,3583,3608,3658,3733,3758,3808,3833,3858,3958,4008,4033,4083,4133,4183]
theorem b1326h0 : collect HardinSingle.event 18309530965 b1326i0=some (18,0,0) := by decide +kernel
def b1326i1 : List ℕ := [4233,4283,4308,4383,4433,4458,4508,5033,5058,5083,5133,5233,5283,5383,5433,5458,5483,5508]
theorem b1326h1 : collect HardinSingle.event 18309530965 b1326i1=some (18,0,0) := by decide +kernel
def b1326i2 : List ℕ := [5708,6033,6133,6308,6583]
theorem b1326h2 : collect HardinSingle.event 18309530965 b1326i2=some (5,0,0) := by decide +kernel
def b1326 : Bucket HardinSingle.event := ⟨⟨18309530965,41,0,0⟩,b1326i0++b1326i1++b1326i2,(collect_append b1326i0 (b1326i1++b1326i2) b1326h0 (collect_append b1326i1 (b1326i2) b1326h1 b1326h2))⟩
def b1327 : Bucket HardinSingle.event := ⟨⟨18320719873,11,2,0⟩,[222,322],by decide +kernel⟩
def b1328 : Bucket HardinSingle.event := ⟨⟨18321838081,33,5,0⟩,[672,747,1022,1197,1272],by decide +kernel⟩
def b1329 : Bucket HardinSingle.event := ⟨⟨18322956289,41,6,0⟩,[372,422,472,647,947,1172],by decide +kernel⟩
def b1330 : Bucket HardinSingle.event := ⟨⟨18322956562,30,4,0⟩,[797,847,1097,1247],by decide +kernel⟩
def b1331 : Bucket HardinSingle.event := ⟨⟨18322956835,38,5,0⟩,[522,572,897,997,1147],by decide +kernel⟩
def b1332 : Bucket HardinSingle.event := ⟨⟨18324074497,33,5,0⟩,[247,272,297,347,622],by decide +kernel⟩
def b1333 : Bucket HardinSingle.event := ⟨⟨18324074770,46,6,0⟩,[697,722,772,1047,1072,1222],by decide +kernel⟩
def b1334 : Bucket HardinSingle.event := ⟨⟨18324075043,80,10,0⟩,[397,447,497,547,597,822,872,922,972,1122],by decide +kernel⟩
def b1335 : Bucket HardinSingle.event := ⟨⟨18325192705,11,2,0⟩,[217,317],by decide +kernel⟩
def b1336 : Bucket HardinSingle.event := ⟨⟨18325192978,33,5,0⟩,[667,742,1017,1192,1267],by decide +kernel⟩
def b1337 : Bucket HardinSingle.event := ⟨⟨18325193251,109,15,0⟩,[367,417,467,517,567,642,792,842,892,942,992,1092,1142,1167,1242],by decide +kernel⟩
def b1338i0 : List ℕ := [242,267,292,342,392,442,492,542,592,617,692,717,767,817,867,917,967,1042]
theorem b1338h0 : collect HardinSingle.event 18325193524 b1338i0=some (136,18,0) := by decide +kernel
def b1338i1 : List ℕ := [1067,1117,1217]
theorem b1338h1 : collect HardinSingle.event 18325193524 b1338i1=some (23,3,0) := by decide +kernel
def b1338 : Bucket HardinSingle.event := ⟨⟨18325193524,159,21,0⟩,b1338i0++b1338i1,(collect_append b1338i0 (b1338i1) b1338h0 b1338h1)⟩
def b1339i0 : List ℕ := [212,237,262,287,312,337,362,387,412,437,462,487,512,537,562,587,612,637]
theorem b1339h0 : collect HardinSingle.event 18325193797 b1339i0=some (949,263,18) := by decide +kernel
def b1339i1 : List ℕ := [662,687,712,737,762,787,812,837,862,887,912,937,962,987,1012,1037,1062,1087]
theorem b1339h1 : collect HardinSingle.event 18325193797 b1339i1=some (943,262,18) := by decide +kernel
def b1339i2 : List ℕ := [1112,1137,1162,1187,1212,1237,1262]
theorem b1339h2 : collect HardinSingle.event 18325193797 b1339i2=some (346,99,7) := by decide +kernel
def b1339 : Bucket HardinSingle.event := ⟨⟨18325193797,2238,624,43⟩,b1339i0++b1339i1++b1339i2,(collect_append b1339i0 (b1339i1++b1339i2) b1339h0 (collect_append b1339i1 (b1339i2) b1339h1 b1339h2))⟩
def g14 : List (Bucket HardinSingle.event) := [b1296,b1297,b1298,b1299,b1300,b1301,b1302,b1303,b1304,b1305,b1306,b1307,b1308,b1309,b1310,b1311,b1312,b1313,b1314,b1315,b1316,b1317,b1318,b1319,b1320,b1321,b1322,b1323,b1324,b1325,b1326,b1327,b1328,b1329,b1330,b1331,b1332,b1333,b1334,b1335,b1336,b1337,b1338,b1339]
theorem hm14 : HardinMask.cover (g14.flatMap Bucket.ids) = 0x2000001000000800000400000200000100000080000040000020000010000008000004000000000000000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000000000000000000000000000000000000000000000000000000000000000000000000020000010000000000004000000000001000000800000000000200000100000080000040000020000000000008000004000002000001000000800000000000200000100000080000040000020000010000008000004000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000008000004000002000000000000800000400000200000100000080000000000020000010000008000000000002000001000000800000400000200000100000000000040000020000010000008000004000002000001000000000000400000200000100000080000040000000000010000008000004000002000001000000800000400000200000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000118c0008c6000c63000231800318c000842000c6300021080010840018c6000c63000631800318c0018c6000421000631800318c0018c6000421000631800318c0018c6000c63000631800318c0008c6000c63000210800318c0018c6000463000631800318c000842000c63000631800118c0018c6000c63000631800318c0018c6000c6300000000000000000000000000000000000000000000000000000 := by decide +kernel
theorem hl14 : (g14.flatMap Bucket.ids).length = 325 := by decide +kernel
end HardinVerified
namespace HardinVerified
open HistAudit
def b1340i0 : List ℕ := [3407,3432,3457,3482,3507,3532,3557,3582,3607,3632,3657,3682,3707,3732,3757,3782,3807,3832]
theorem b1340h0 : collect HardinSingle.event 18326312278 b1340i0=some (124,18,0) := by decide +kernel
def b1340i1 : List ℕ := [3857,3882,3907,3932,3957,3982,4007,4032,4057,4082,4107,4132,4157,4182,4207,4232,4257,4282]
theorem b1340h1 : collect HardinSingle.event 18326312278 b1340i1=some (130,18,0) := by decide +kernel
def b1340i2 : List ℕ := [4307,4332,4357,4382,4407,4432,4457,4482,4507,4532,5032,5057,5082,5107,5132,5157,5182,5207]
theorem b1340h2 : collect HardinSingle.event 18326312278 b1340i2=some (131,18,0) := by decide +kernel
def b1340i3 : List ℕ := [5232,5257,5282,5307,5332,5357,5382,5407,5432,5457,5482,5507,5532,5557,5582,5607,5632,5657]
theorem b1340h3 : collect HardinSingle.event 18326312278 b1340i3=some (135,18,0) := by decide +kernel
def b1340i4 : List ℕ := [5682,5707,5732,5757,5782,6032,6057,6082,6107,6132,6157,6182,6207,6232,6257,6282,6307,6332]
theorem b1340h4 : collect HardinSingle.event 18326312278 b1340i4=some (127,18,0) := by decide +kernel
def b1340i5 : List ℕ := [6357,6382,6407,6432,6457,6482,6557,6582,6607,6632,6657,6682,6707,6732,6757,6782,6807,6832]
theorem b1340h5 : collect HardinSingle.event 18326312278 b1340i5=some (111,18,0) := by decide +kernel
def b1340 : Bucket HardinSingle.event := ⟨⟨18326312278,758,108,0⟩,b1340i0++b1340i1++b1340i2++b1340i3++b1340i4++b1340i5,(collect_append b1340i0 (b1340i1++b1340i2++b1340i3++b1340i4++b1340i5) b1340h0 (collect_append b1340i1 (b1340i2++b1340i3++b1340i4++b1340i5) b1340h1 (collect_append b1340i2 (b1340i3++b1340i4++b1340i5) b1340h2 (collect_append b1340i3 (b1340i4++b1340i5) b1340h3 (collect_append b1340i4 (b1340i5) b1340h4 b1340h5)))))⟩
def b1341 : Bucket HardinSingle.event := ⟨⟨18605932545,3,0,0⟩,[1296,1421,1846],by decide +kernel⟩
def b1342 : Bucket HardinSingle.event := ⟨⟨18607050753,7,0,0⟩,[5046,5146,6046,6571,6596,6821,6846],by decide +kernel⟩
def b1343 : Bucket HardinSingle.event := ⟨⟨18607120385,3,0,0⟩,[2371,2446,2721],by decide +kernel⟩
def b1344 : Bucket HardinSingle.event := ⟨⟨18607120675,1,0,0⟩,[2996],by decide +kernel⟩
def b1345 : Bucket HardinSingle.event := ⟨⟨18608168961,5,0,0⟩,[4646,5021,5846,6521,6546],by decide +kernel⟩
def b1346 : Bucket HardinSingle.event := ⟨⟨18608169234,4,0,0⟩,[5521,6346,6771,6796],by decide +kernel⟩
def b1347 : Bucket HardinSingle.event := ⟨⟨18608169507,4,0,0⟩,[4896,5721,6021,6496],by decide +kernel⟩
def b1348 : Bucket HardinSingle.event := ⟨⟨18608238593,6,0,0⟩,[1546,1596,1646,1996,2021,2046],by decide +kernel⟩
def b1349 : Bucket HardinSingle.event := ⟨⟨18608238866,2,0,0⟩,[5246,5296],by decide +kernel⟩
def b1350 : Bucket HardinSingle.event := ⟨⟨18608238883,5,0,0⟩,[2546,2596,2796,2821,3096],by decide +kernel⟩
def b1351 : Bucket HardinSingle.event := ⟨⟨18608239156,4,0,0⟩,[1746,1796,2671,5396],by decide +kernel⟩
def b1352 : Bucket HardinSingle.event := ⟨⟨18609287169,3,0,0⟩,[4571,4996,5821],by decide +kernel⟩
def b1353 : Bucket HardinSingle.event := ⟨⟨18609287442,5,0,0⟩,[5446,6246,6321,6721,6746],by decide +kernel⟩
def b1354 : Bucket HardinSingle.event := ⟨⟨18609287715,9,0,0⟩,[4796,4871,4971,5646,5796,5971,5996,6446,6471],by decide +kernel⟩
def b1355 : Bucket HardinSingle.event := ⟨⟨18609287988,5,0,0⟩,[4621,4846,5496,5696,6296],by decide +kernel⟩
def b1356 : Bucket HardinSingle.event := ⟨⟨18609356801,7,0,0⟩,[1346,1371,1396,1446,1896,1921,1946],by decide +kernel⟩
def b1357 : Bucket HardinSingle.event := ⟨⟨18609357074,7,0,0⟩,[5096,5121,5171,6096,6121,6646,6671],by decide +kernel⟩
def b1358 : Bucket HardinSingle.event := ⟨⟨18609357091,7,0,0⟩,[2396,2421,2471,2746,2771,3021,3046],by decide +kernel⟩
def b1359 : Bucket HardinSingle.event := ⟨⟨18609357347,6,0,0⟩,[4696,4946,5571,5771,5921,6396],by decide +kernel⟩
def b1360 : Bucket HardinSingle.event := ⟨⟨18609357364,14,0,0⟩,[1571,1621,1671,1771,1821,2071,2571,2621,2696,2846,3121,5271,5321,5421],by decide +kernel⟩
def b1361 : Bucket HardinSingle.event := ⟨⟨18610475009,3,0,0⟩,[1291,1416,1841],by decide +kernel⟩
def b1362 : Bucket HardinSingle.event := ⟨⟨18610475282,7,0,0⟩,[5041,5141,6041,6566,6591,6816,6841],by decide +kernel⟩
def b1363 : Bucket HardinSingle.event := ⟨⟨18610475299,4,0,0⟩,[2366,2441,2716,2991],by decide +kernel⟩
def b1364 : Bucket HardinSingle.event := ⟨⟨18610475555,14,0,0⟩,[4641,4891,5016,5516,5716,5841,5866,6016,6341,6491,6516,6541,6766,6791],by decide +kernel⟩
def b1365 : Bucket HardinSingle.event := ⟨⟨18610475572,17,0,0⟩,[1541,1591,1641,1741,1791,1991,2016,2041,2541,2591,2666,2791,2816,3091,5241,5291,5391],by decide +kernel⟩
def b1366i0 : List ℕ := [4566,4616,4791,4841,4866,4966,4991,5441,5491,5641,5691,5791,5816,5966,5991,6241,6291,6316]
theorem b1366h0 : collect HardinSingle.event 18610475828 b1366i0=some (18,0,0) := by decide +kernel
def b1366i1 : List ℕ := [6441,6466,6716,6741]
theorem b1366h1 : collect HardinSingle.event 18610475828 b1366i1=some (4,0,0) := by decide +kernel
def b1366 : Bucket HardinSingle.event := ⟨⟨18610475828,22,0,0⟩,b1366i0++b1366i1,(collect_append b1366i0 (b1366i1) b1366h0 b1366h1)⟩
def b1367i0 : List ℕ := [1341,1366,1391,1441,1566,1616,1666,1766,1816,1891,1916,1941,2066,2391,2416,2466,2566,2616]
theorem b1367h0 : collect HardinSingle.event 18610475845 b1367i0=some (18,0,0) := by decide +kernel
def b1367i1 : List ℕ := [2691,2741,2766,2841,3016,3041,3116,4691,4941,5091,5116,5166,5266,5316,5416,5566,5766,5916]
theorem b1367h1 : collect HardinSingle.event 18610475845 b1367i1=some (18,0,0) := by decide +kernel
def b1367i2 : List ℕ := [6091,6116,6391,6641,6666]
theorem b1367h2 : collect HardinSingle.event 18610475845 b1367i2=some (5,0,0) := by decide +kernel
def b1367 : Bucket HardinSingle.event := ⟨⟨18610475845,41,0,0⟩,b1367i0++b1367i1++b1367i2,(collect_append b1367i0 (b1367i1++b1367i2) b1367h0 (collect_append b1367i1 (b1367i2) b1367h1 b1367h2))⟩
def g15 : List (Bucket HardinSingle.event) := [b1340,b1341,b1342,b1343,b1344,b1345,b1346,b1347,b1348,b1349,b1350,b1351,b1352,b1353,b1354,b1355,b1356,b1357,b1358,b1359,b1360,b1361,b1362,b1363,b1364,b1365,b1366,b1367]
theorem hm15 : HardinMask.cover (g15.flatMap Bucket.ids) = 0x42010021008010804008402004201002100800000400840200420100000080108040084020042000021000010804008402004201000000801080400000200420100210080108040000020042010000008000004000002000001002100801080400000200420100210000108000084000000000021000000000000400004200002100001080400840200000100210080108040000020042010000008000004008402000001002100801080400000200420100210080108040000020000010021008010804008402004201000000800000400840200420100210080108040000020042010021000010800008400004200000000001080000840000420000000000108000000000000000000000010800000000004200002100000000000840000000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000000000000000000000000000000000000000000000000000000000000000000002100001080000000000420000210000108000000000000000000000000000000000004200002100001080000840000420000210000108000084000000000021000010800008400004200000000000000000840000420000210000108000084000000000000000000000000000000000000000000000000000000000000000000000000084000042000021000010800000000004200002100001080000000000420000210000108000084000042000000000000000008400004200002100001080000840000420000000000000000000000042000021000010800008400004200000000001080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
theorem hl15 : (g15.flatMap Bucket.ids).length = 323 := by decide +kernel
end HardinVerified
namespace HardinVerified
open HistAudit
def b1368i0 : List ℕ := [1286,1336,1361,1386,1411,1436,1536,1561,1586,1611,1636,1661,1736,1761,1786,1811,1836,1886]
theorem b1368h0 : collect HardinSingle.event 18610476118 b1368i0=some (138,18,0) := by decide +kernel
def b1368i1 : List ℕ := [1911,1936,1986,2011,2036,2061,2361,2386,2411,2436,2461,2536,2561,2586,2611,2661,2686,2711]
theorem b1368h1 : collect HardinSingle.event 18610476118 b1368i1=some (129,18,0) := by decide +kernel
def b1368i2 : List ℕ := [2736,2761,2786,2811,2836,2986,3011,3036,3086,3111,4561,4611,4636,4686,4786,4836,4861,4886]
theorem b1368h2 : collect HardinSingle.event 18610476118 b1368i2=some (121,18,0) := by decide +kernel
def b1368i3 : List ℕ := [4936,4961,4986,5011,5036,5086,5111,5136,5161,5236,5261,5286,5311,5386,5411,5436,5486,5511]
theorem b1368h3 : collect HardinSingle.event 18610476118 b1368i3=some (122,18,0) := by decide +kernel
def b1368i4 : List ℕ := [5561,5636,5686,5711,5761,5786,5811,5836,5861,5911,5961,5986,6011,6036,6086,6111,6236,6286]
theorem b1368h4 : collect HardinSingle.event 18610476118 b1368i4=some (120,18,0) := by decide +kernel
def b1368i5 : List ℕ := [6311,6336,6386,6436,6461,6486,6511,6536,6561,6586,6636,6661,6711,6736,6761,6786,6811,6836]
theorem b1368h5 : collect HardinSingle.event 18610476118 b1368i5=some (128,18,0) := by decide +kernel
def b1368 : Bucket HardinSingle.event := ⟨⟨18610476118,758,108,0⟩,b1368i0++b1368i1++b1368i2++b1368i3++b1368i4++b1368i5,(collect_append b1368i0 (b1368i1++b1368i2++b1368i3++b1368i4++b1368i5) b1368h0 (collect_append b1368i1 (b1368i2++b1368i3++b1368i4++b1368i5) b1368h1 (collect_append b1368i2 (b1368i3++b1368i4++b1368i5) b1368h2 (collect_append b1368i3 (b1368i4++b1368i5) b1368h3 (collect_append b1368i4 (b1368i5) b1368h4 b1368h5)))))⟩
def b1369 : Bucket HardinSingle.event := ⟨⟨21479031553,3,0,0⟩,[4174,4274,4549],by decide +kernel⟩
def b1370 : Bucket HardinSingle.event := ⟨⟨21480080385,3,0,0⟩,[4169,4269,4544],by decide +kernel⟩
def b1371 : Bucket HardinSingle.event := ⟨⟨21480080641,13,3,0⟩,[4164,4264,4539],by decide +kernel⟩
def b1372 : Bucket HardinSingle.event := ⟨⟨21746418177,2,0,0⟩,[5649,5799],by decide +kernel⟩
def b1373 : Bucket HardinSingle.event := ⟨⟨21746418433,1,0,0⟩,[5699],by decide +kernel⟩
def b1374 : Bucket HardinSingle.event := ⟨⟨21747532289,2,0,0⟩,[5574,5774],by decide +kernel⟩
def b1375 : Bucket HardinSingle.event := ⟨⟨21747532561,5,0,0⟩,[2574,2699,3124,5274,5424],by decide +kernel⟩
def b1376 : Bucket HardinSingle.event := ⟨⟨21748581121,3,0,0⟩,[5644,5694,5794],by decide +kernel⟩
def b1377 : Bucket HardinSingle.event := ⟨⟨21748581393,7,0,0⟩,[2569,2694,3119,5269,5419,5569,5769],by decide +kernel⟩
def b1378 : Bucket HardinSingle.event := ⟨⟨21748581649,54,10,0⟩,[2564,2689,3114,5264,5414,5564,5639,5689,5764,5789],by decide +kernel⟩
def b1379 : Bucket HardinSingle.event := ⟨⟨22014918913,1,0,0⟩,[5199],by decide +kernel⟩
def b1380 : Bucket HardinSingle.event := ⟨⟨22014919185,2,0,0⟩,[2499,3074],by decide +kernel⟩
def b1381 : Bucket HardinSingle.event := ⟨⟨22014919441,2,0,0⟩,[2649,5349],by decide +kernel⟩
def b1382 : Bucket HardinSingle.event := ⟨⟨22015968001,1,0,0⟩,[5674],by decide +kernel⟩
def b1383 : Bucket HardinSingle.event := ⟨⟨22016033297,2,0,0⟩,[2149,2924],by decide +kernel⟩
def b1384 : Bucket HardinSingle.event := ⟨⟨22016033569,3,0,0⟩,[3649,3799,4424],by decide +kernel⟩
def b1385 : Bucket HardinSingle.event := ⟨⟨22017082129,5,0,0⟩,[2494,2644,3069,5194,5344],by decide +kernel⟩
def b1386 : Bucket HardinSingle.event := ⟨⟨22017082385,3,0,0⟩,[5544,5669,5744],by decide +kernel⟩
def b1387 : Bucket HardinSingle.event := ⟨⟨22017082401,5,0,0⟩,[2144,2919,3644,3794,4419],by decide +kernel⟩
def b1388 : Bucket HardinSingle.event := ⟨⟨22017082657,77,13,0⟩,[2139,2489,2639,2914,3064,3639,3789,4414,5189,5339,5539,5664,5739],by decide +kernel⟩
def b1389 : Bucket HardinSingle.event := ⟨⟨22030582017,1,0,0⟩,[6349],by decide +kernel⟩
def b1390 : Bucket HardinSingle.event := ⟨⟨22030582273,1,0,0⟩,[6499],by decide +kernel⟩
def b1391 : Bucket HardinSingle.event := ⟨⟨22032814337,1,0,0⟩,[6124],by decide +kernel⟩
def b1392 : Bucket HardinSingle.event := ⟨⟨22032814882,3,0,0⟩,[1624,1824,2849],by decide +kernel⟩
def b1393 : Bucket HardinSingle.event := ⟨⟨22033863169,2,0,0⟩,[6344,6494],by decide +kernel⟩
def b1394 : Bucket HardinSingle.event := ⟨⟨22033863425,1,0,0⟩,[6469],by decide +kernel⟩
def b1395 : Bucket HardinSingle.event := ⟨⟨22033863714,4,0,0⟩,[1619,1819,2844,6119],by decide +kernel⟩
def b1396 : Bucket HardinSingle.event := ⟨⟨22033863970,45,7,0⟩,[1614,1814,2839,6114,6339,6464,6489],by decide +kernel⟩
def b1397 : Bucket HardinSingle.event := ⟨⟨22047359233,1,0,0⟩,[6799],by decide +kernel⟩
def b1398 : Bucket HardinSingle.event := ⟨⟨22048477441,1,0,0⟩,[6199],by decide +kernel⟩
def b1399 : Bucket HardinSingle.event := ⟨⟨22049526273,1,0,0⟩,[6424],by decide +kernel⟩
def b1400 : Bucket HardinSingle.event := ⟨⟨22049595649,1,0,0⟩,[6674],by decide +kernel⟩
def b1401 : Bucket HardinSingle.event := ⟨⟨22049595922,1,0,0⟩,[3349],by decide +kernel⟩
def b1402 : Bucket HardinSingle.event := ⟨⟨22049596195,2,0,0⟩,[2074,3999],by decide +kernel⟩
def b1403 : Bucket HardinSingle.event := ⟨⟨22050644481,1,0,0⟩,[6794],by decide +kernel⟩
def b1404 : Bucket HardinSingle.event := ⟨⟨22050644754,1,0,0⟩,[6194],by decide +kernel⟩
def b1405 : Bucket HardinSingle.event := ⟨⟨22050645010,1,0,0⟩,[6419],by decide +kernel⟩
def b1406 : Bucket HardinSingle.event := ⟨⟨22050645027,4,0,0⟩,[2069,3344,3994,6669],by decide +kernel⟩
def b1407 : Bucket HardinSingle.event := ⟨⟨22050645283,47,7,0⟩,[2064,3339,3989,6189,6414,6664,6789],by decide +kernel⟩
def b1408 : Bucket HardinSingle.event := ⟨⟨22283419921,1,0,0⟩,[3574],by decide +kernel⟩
def b1409 : Bucket HardinSingle.event := ⟨⟨22283420177,1,0,0⟩,[2949],by decide +kernel⟩
def b1410 : Bucket HardinSingle.event := ⟨⟨22283420193,1,0,0⟩,[4374],by decide +kernel⟩
def b1411 : Bucket HardinSingle.event := ⟨⟨22283420449,2,0,0⟩,[2324,3724],by decide +kernel⟩
def b1412 : Bucket HardinSingle.event := ⟨⟨22284469009,4,0,0⟩,[2524,5224,5374,5624],by decide +kernel⟩
def b1413 : Bucket HardinSingle.event := ⟨⟨22284534305,2,0,0⟩,[4074,4499],by decide +kernel⟩
def b1414 : Bucket HardinSingle.event := ⟨⟨22284534577,1,0,0⟩,[4224],by decide +kernel⟩
def b1415 : Bucket HardinSingle.event := ⟨⟨22285583137,5,0,0⟩,[2319,2944,3569,3719,4369],by decide +kernel⟩
def b1416 : Bucket HardinSingle.event := ⟨⟨22285583393,6,0,0⟩,[2119,2519,2894,5219,5369,5619],by decide +kernel⟩
def b1417 : Bucket HardinSingle.event := ⟨⟨22285583409,3,0,0⟩,[4069,4219,4494],by decide +kernel⟩
def b1418 : Bucket HardinSingle.event := ⟨⟨22285583665,82,14,0⟩,[2114,2314,2514,2889,2939,3564,3714,4064,4214,4364,4489,5214,5364,5614],by decide +kernel⟩
def b1419 : Bucket HardinSingle.event := ⟨⟨22299082753,1,0,0⟩,[4649],by decide +kernel⟩
def b1420 : Bucket HardinSingle.event := ⟨⟨22299083281,1,0,0⟩,[4899],by decide +kernel⟩
def b1421 : Bucket HardinSingle.event := ⟨⟨22300131841,1,0,0⟩,[6449],by decide +kernel⟩
def b1422 : Bucket HardinSingle.event := ⟨⟨22300132113,1,0,0⟩,[6299],by decide +kernel⟩
def b1423 : Bucket HardinSingle.event := ⟨⟨22300200961,1,0,0⟩,[1549],by decide +kernel⟩
def b1424 : Bucket HardinSingle.event := ⟨⟨22300201506,1,0,0⟩,[2799],by decide +kernel⟩
def b1425 : Bucket HardinSingle.event := ⟨⟨22300201762,1,0,0⟩,[1749],by decide +kernel⟩
def b1426 : Bucket HardinSingle.event := ⟨⟨22301250049,1,0,0⟩,[6399],by decide +kernel⟩
def b1427 : Bucket HardinSingle.event := ⟨⟨22301315345,1,0,0⟩,[5124],by decide +kernel⟩
def b1428 : Bucket HardinSingle.event := ⟨⟨22301315618,2,0,0⟩,[2424,3049],by decide +kernel⟩
def b1429 : Bucket HardinSingle.event := ⟨⟨22301315890,2,0,0⟩,[2624,5324],by decide +kernel⟩
def b1430 : Bucket HardinSingle.event := ⟨⟨22302364177,2,0,0⟩,[4644,4894],by decide +kernel⟩
def b1431 : Bucket HardinSingle.event := ⟨⟨22302364433,4,0,0⟩,[4869,6244,6294,6444],by decide +kernel⟩
def b1432 : Bucket HardinSingle.event := ⟨⟨22302364450,3,0,0⟩,[1544,1744,2794],by decide +kernel⟩
def b1433 : Bucket HardinSingle.event := ⟨⟨22302364706,2,0,0⟩,[6094,6394],by decide +kernel⟩
def b1434 : Bucket HardinSingle.event := ⟨⟨22302364722,5,0,0⟩,[2419,2619,3044,5119,5319],by decide +kernel⟩
def b1435 : Bucket HardinSingle.event := ⟨⟨22302364978,108,16,0⟩,[1539,1739,2414,2614,2789,3039,4639,4864,4889,5114,5314,6089,6239,6289,6389,6439],by decide +kernel⟩
def b1436 : Bucket HardinSingle.event := ⟨⟨22314745857,2,0,0⟩,[6574,6849],by decide +kernel⟩
def b1437 : Bucket HardinSingle.event := ⟨⟨22315864065,2,0,0⟩,[3274,3399],by decide +kernel⟩
def b1438 : Bucket HardinSingle.event := ⟨⟨22316908801,1,0,0⟩,[6749],by decide +kernel⟩
def b1439 : Bucket HardinSingle.event := ⟨⟨22316978177,1,0,0⟩,[3224],by decide +kernel⟩
def b1440 : Bucket HardinSingle.event := ⟨⟨22316982273,1,0,0⟩,[2024],by decide +kernel⟩
def b1441 : Bucket HardinSingle.event := ⟨⟨22316982546,1,0,0⟩,[3949],by decide +kernel⟩
def b1442 : Bucket HardinSingle.event := ⟨⟨22318027009,2,0,0⟩,[6074,6699],by decide +kernel⟩
def b1443 : Bucket HardinSingle.event := ⟨⟨22318027265,1,0,0⟩,[6374],by decide +kernel⟩
def b1444 : Bucket HardinSingle.event := ⟨⟨22318027281,1,0,0⟩,[4724],by decide +kernel⟩
def b1445 : Bucket HardinSingle.event := ⟨⟨22318027537,1,0,0⟩,[6274],by decide +kernel⟩
def b1446 : Bucket HardinSingle.event := ⟨⟨22318096385,2,0,0⟩,[1399,1949],by decide +kernel⟩
def b1447 : Bucket HardinSingle.event := ⟨⟨22318096658,2,0,0⟩,[3499,3899],by decide +kernel⟩
def b1448 : Bucket HardinSingle.event := ⟨⟨22318096930,1,0,0⟩,[2199],by decide +kernel⟩
def b1449 : Bucket HardinSingle.event := ⟨⟨22318096931,2,0,0⟩,[2774,4349],by decide +kernel⟩
def b1450 : Bucket HardinSingle.event := ⟨⟨22318097203,2,0,0⟩,[1674,3699],by decide +kernel⟩
def b1451 : Bucket HardinSingle.event := ⟨⟨22319145217,2,0,0⟩,[6569,6844],by decide +kernel⟩
def b1452 : Bucket HardinSingle.event := ⟨⟨22319145473,1,0,0⟩,[6769],by decide +kernel⟩
def b1453 : Bucket HardinSingle.event := ⟨⟨22319145489,1,0,0⟩,[5869],by decide +kernel⟩
def b1454 : Bucket HardinSingle.event := ⟨⟨22319145490,2,0,0⟩,[3269,3394],by decide +kernel⟩
def b1455 : Bucket HardinSingle.event := ⟨⟨22319145745,1,0,0⟩,[6744],by decide +kernel⟩
def b1456 : Bucket HardinSingle.event := ⟨⟨22319145746,1,0,0⟩,[6169],by decide +kernel⟩
def b1457 : Bucket HardinSingle.event := ⟨⟨22319145762,2,0,0⟩,[1494,3219],by decide +kernel⟩
def b1458 : Bucket HardinSingle.event := ⟨⟨22319145763,2,0,0⟩,[2019,3944],by decide +kernel⟩
def b1459 : Bucket HardinSingle.event := ⟨⟨22319146018,5,0,0⟩,[4719,6069,6269,6369,6694],by decide +kernel⟩
def b1460 : Bucket HardinSingle.event := ⟨⟨22319146035,9,0,0⟩,[1394,1669,1944,2194,2769,3494,3694,3894,4344],by decide +kernel⟩
def b1461i0 : List ℕ := [1389,1489,1664,1939,2014,2189,2764,3214,3264,3389,3489,3689,3889,3939,4339,4714,5864,6064]
theorem b1461h0 : collect HardinSingle.event 22319146291 b1461i0=some (132,18,0) := by decide +kernel
def b1461i1 : List ℕ := [6164,6264,6364,6564,6689,6739,6764,6839]
theorem b1461h1 : collect HardinSingle.event 22319146291 b1461i1=some (56,8,0) := by decide +kernel
def b1461 : Bucket HardinSingle.event := ⟨⟨22319146291,188,26,0⟩,b1461i0++b1461i1,(collect_append b1461i0 (b1461i1) b1461h0 b1461h1)⟩
def b1462 : Bucket HardinSingle.event := ⟨⟨22331523073,1,0,0⟩,[6824],by decide +kernel⟩
def b1463 : Bucket HardinSingle.event := ⟨⟨22332641281,2,0,0⟩,[3374,5024],by decide +kernel⟩
def b1464 : Bucket HardinSingle.event := ⟨⟨22333690113,1,0,0⟩,[6724],by decide +kernel⟩
def b1465 : Bucket HardinSingle.event := ⟨⟨22333759489,2,0,0⟩,[1974,1999],by decide +kernel⟩
def b1466 : Bucket HardinSingle.event := ⟨⟨22333759762,1,0,0⟩,[3924],by decide +kernel⟩
def b1467 : Bucket HardinSingle.event := ⟨⟨22334808321,2,0,0⟩,[6624,6649],by decide +kernel⟩
def g16 : List (Bucket HardinSingle.event) := [b1368,b1369,b1370,b1371,b1372,b1373,b1374,b1375,b1376,b1377,b1378,b1379,b1380,b1381,b1382,b1383,b1384,b1385,b1386,b1387,b1388,b1389,b1390,b1391,b1392,b1393,b1394,b1395,b1396,b1397,b1398,b1399,b1400,b1401,b1402,b1403,b1404,b1405,b1406,b1407,b1408,b1409,b1410,b1411,b1412,b1413,b1414,b1415,b1416,b1417,b1418,b1419,b1420,b1421,b1422,b1423,b1424,b1425,b1426,b1427,b1428,b1429,b1430,b1431,b1432,b1433,b1434,b1435,b1436,b1437,b1438,b1439,b1440,b1441,b1442,b1443,b1444,b1445,b1446,b1447,b1448,b1449,b1450,b1451,b1452,b1453,b1454,b1455,b1456,b1457,b1458,b1459,b1460,b1461,b1462,b1463,b1464,b1465,b1466,b1467]
theorem hm16 : HardinMask.cover (g16.flatMap Bucket.ids) = 0x210900100080084240002120021090010008008420004212002001001000000000400421200000100000080084240002120021090010840008424004210002109000000800842400421000010900000000084200002100000000010848000424004210000001000000800000400000200000000000080000000002120000010000008008424004212000108000000800842400421000210900108400000000042120001080000008000004000000000001001084800000400421000210800108480000040042120000010010840008420000002000001001084800000400000000000100100080000040000020000010000000008424000212000001000000000000400000000000000108400000040000000021090000008000000000002002108000000000842000000000000000108400000000042100021080000000000000004210000000001084000000000421000000000000000000000042100000000000000008420000000002108001000000842000000000000000000000084200000000000000010840008420000000002108000000000000000421000000000000000084200000000000000000000008420004000002108000000000000000421000000000108400000000000000000000010848000004004210002109000000800000400000000210800108400004200000000021090000008008424004212000001000000800842400000200210800108480000040042120000010010840008420000002000001001084800000400000200000000108400000000000000000000000000008420000000002108000084000000000421200000100108480080040040000021090000008000004000000000001001084800000400000200210900000000000000042120000010010848000004000002002109000000000042000000000000100000080084240000020000010000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
theorem hl16 : (g16.flatMap Bucket.ids).length = 393 := by decide +kernel
end HardinVerified
namespace HardinVerified
open HistAudit
def b1468 : Bucket HardinSingle.event := ⟨⟨22334808594,1,0,0⟩,[3324],by decide +kernel⟩
def b1469 : Bucket HardinSingle.event := ⟨⟨22334808850,1,0,0⟩,[6224],by decide +kernel⟩
def b1470 : Bucket HardinSingle.event := ⟨⟨22334877697,1,0,0⟩,[1449],by decide +kernel⟩
def b1471 : Bucket HardinSingle.event := ⟨⟨22334877970,2,0,0⟩,[3549,5174],by decide +kernel⟩
def b1472 : Bucket HardinSingle.event := ⟨⟨22334878243,2,0,0⟩,[2474,4124],by decide +kernel⟩
def b1473 : Bucket HardinSingle.event := ⟨⟨22335926529,1,0,0⟩,[6819],by decide +kernel⟩
def b1474 : Bucket HardinSingle.event := ⟨⟨22335926802,2,0,0⟩,[3369,5019],by decide +kernel⟩
def b1475 : Bucket HardinSingle.event := ⟨⟨22335927058,1,0,0⟩,[6719],by decide +kernel⟩
def b1476 : Bucket HardinSingle.event := ⟨⟨22335927075,3,0,0⟩,[1969,1994,3919],by decide +kernel⟩
def b1477 : Bucket HardinSingle.event := ⟨⟨22335927331,4,0,0⟩,[3319,6219,6619,6644],by decide +kernel⟩
def b1478 : Bucket HardinSingle.event := ⟨⟨22335927348,5,0,0⟩,[1444,2469,3544,4119,5169],by decide +kernel⟩
def b1479 : Bucket HardinSingle.event := ⟨⟨22335927604,116,16,0⟩,[1439,1964,1989,2464,3314,3364,3539,3914,4114,5014,5164,6214,6614,6639,6714,6814],by decide +kernel⟩
def b1480 : Bucket HardinSingle.event := ⟨⟨22551921185,2,0,0⟩,[4149,4524],by decide +kernel⟩
def b1481 : Bucket HardinSingle.event := ⟨⟨22551921457,1,0,0⟩,[4249],by decide +kernel⟩
def b1482 : Bucket HardinSingle.event := ⟨⟨22552970017,5,0,0⟩,[2249,2349,2974,3599,3749],by decide +kernel⟩
def b1483 : Bucket HardinSingle.event := ⟨⟨22554084145,3,0,0⟩,[4144,4244,4519],by decide +kernel⟩
def b1484 : Bucket HardinSingle.event := ⟨⟨22554084401,7,0,0⟩,[2244,2344,2969,3594,3744,4044,4469],by decide +kernel⟩
def b1485 : Bucket HardinSingle.event := ⟨⟨22554084673,54,10,0⟩,[2239,2339,2964,3589,3739,4039,4139,4239,4464,4514],by decide +kernel⟩
def b1486 : Bucket HardinSingle.event := ⟨⟨22567584017,1,0,0⟩,[5524],by decide +kernel⟩
def b1487 : Bucket HardinSingle.event := ⟨⟨22567584289,1,0,0⟩,[5724],by decide +kernel⟩
def b1488 : Bucket HardinSingle.event := ⟨⟨22568632849,2,0,0⟩,[4799,4974],by decide +kernel⟩
def b1489 : Bucket HardinSingle.event := ⟨⟨22568633121,2,0,0⟩,[4849,5499],by decide +kernel⟩
def b1490 : Bucket HardinSingle.event := ⟨⟨22568702225,1,0,0⟩,[5249],by decide +kernel⟩
def b1491 : Bucket HardinSingle.event := ⟨⟨22568702498,2,0,0⟩,[2549,3099],by decide +kernel⟩
def b1492 : Bucket HardinSingle.event := ⟨⟨22568702770,2,0,0⟩,[2674,5399],by decide +kernel⟩
def b1493 : Bucket HardinSingle.event := ⟨⟨22569751057,2,0,0⟩,[4699,4949],by decide +kernel⟩
def b1494 : Bucket HardinSingle.event := ⟨⟨22569751330,2,0,0⟩,[1574,1774],by decide +kernel⟩
def b1495 : Bucket HardinSingle.event := ⟨⟨22570865185,2,0,0⟩,[5519,5719],by decide +kernel⟩
def b1496 : Bucket HardinSingle.event := ⟨⟨22570865441,5,0,0⟩,[4794,4844,4969,5444,5494],by decide +kernel⟩
def b1497 : Bucket HardinSingle.event := ⟨⟨22570865458,5,0,0⟩,[2544,2669,3094,5244,5394],by decide +kernel⟩
def b1498 : Bucket HardinSingle.event := ⟨⟨22570865714,7,0,0⟩,[1569,1769,2394,3019,4694,4944,5094],by decide +kernel⟩
def b1499i0 : List ℕ := [1564,1764,2389,2539,2664,3014,3089,4689,4789,4839,4939,4964,5089,5239,5389,5439,5489,5514]
theorem b1499h0 : collect HardinSingle.event 22570865986 b1499i0=some (117,18,0) := by decide +kernel
def b1499i1 : List ℕ := [5714]
theorem b1499h1 : collect HardinSingle.event 22570865986 b1499i1=some (6,1,0) := by decide +kernel
def b1499 : Bucket HardinSingle.event := ⟨⟨22570865986,123,19,0⟩,b1499i0++b1499i1,(collect_append b1499i0 (b1499i1) b1499h0 b1499h1)⟩
def b1500 : Bucket HardinSingle.event := ⟨⟨22583246849,2,0,0⟩,[6049,6599],by decide +kernel⟩
def b1501 : Bucket HardinSingle.event := ⟨⟨22584295953,1,0,0⟩,[6024],by decide +kernel⟩
def b1502 : Bucket HardinSingle.event := ⟨⟨22584365057,2,0,0⟩,[2099,3299],by decide +kernel⟩
def b1503 : Bucket HardinSingle.event := ⟨⟨22584365602,1,0,0⟩,[2874],by decide +kernel⟩
def b1504 : Bucket HardinSingle.event := ⟨⟨22585409809,1,0,0⟩,[6324],by decide +kernel⟩
def b1505 : Bucket HardinSingle.event := ⟨⟨22585410065,1,0,0⟩,[5999],by decide +kernel⟩
def b1506 : Bucket HardinSingle.event := ⟨⟨22585414161,1,0,0⟩,[4749],by decide +kernel⟩
def b1507 : Bucket HardinSingle.event := ⟨⟨22585414434,1,0,0⟩,[1699],by decide +kernel⟩
def b1508 : Bucket HardinSingle.event := ⟨⟨22585483265,2,0,0⟩,[1599,2049],by decide +kernel⟩
def b1509 : Bucket HardinSingle.event := ⟨⟨22585483538,2,0,0⟩,[3624,3974],by decide +kernel⟩
def b1510 : Bucket HardinSingle.event := ⟨⟨22585483810,1,0,0⟩,[2274],by decide +kernel⟩
def b1511 : Bucket HardinSingle.event := ⟨⟨22585483811,2,0,0⟩,[2824,4399],by decide +kernel⟩
def b1512 : Bucket HardinSingle.event := ⟨⟨22585484083,2,0,0⟩,[1799,3774],by decide +kernel⟩
def b1513 : Bucket HardinSingle.event := ⟨⟨22586528017,2,0,0⟩,[5074,6149],by decide +kernel⟩
def b1514 : Bucket HardinSingle.event := ⟨⟨22586528273,3,0,0⟩,[4674,4924,5949],by decide +kernel⟩
def b1515 : Bucket HardinSingle.event := ⟨⟨22586528545,2,0,0⟩,[4824,5474],by decide +kernel⟩
def b1516 : Bucket HardinSingle.event := ⟨⟨22587646225,2,0,0⟩,[6044,6594],by decide +kernel⟩
def b1517 : Bucket HardinSingle.event := ⟨⟨22587646481,3,0,0⟩,[5844,6019,6544],by decide +kernel⟩
def b1518 : Bucket HardinSingle.event := ⟨⟨22587646498,3,0,0⟩,[2094,2869,3294],by decide +kernel⟩
def b1519 : Bucket HardinSingle.event := ⟨⟨22587646753,2,0,0⟩,[5994,6319],by decide +kernel⟩
def b1520 : Bucket HardinSingle.event := ⟨⟨22587646754,4,0,0⟩,[1469,1694,3194,4744],by decide +kernel⟩
def b1521 : Bucket HardinSingle.event := ⟨⟨22587646771,9,0,0⟩,[1594,1794,2044,2269,2819,3619,3769,3969,4394],by decide +kernel⟩
def b1522 : Bucket HardinSingle.event := ⟨⟨22587647026,7,0,0⟩,[4669,4819,4919,5069,5469,5944,6144],by decide +kernel⟩
def b1523 : Bucket HardinSingle.event := ⟨⟨22587647027,6,0,0⟩,[1369,1919,2744,3469,3869,4319],by decide +kernel⟩
def b1524i0 : List ℕ := [1364,1464,1589,1689,1789,1914,2039,2089,2264,2739,2814,2864,3189,3289,3464,3614,3764,3864]
theorem b1524h0 : collect HardinSingle.event 22587647299 b1524i0=some (133,18,0) := by decide +kernel
def b1524i1 : List ℕ := [3964,4314,4389,4664,4739,4814,4914,5064,5464,5839,5939,5989,6014,6039,6139,6314,6539,6589]
theorem b1524h1 : collect HardinSingle.event 22587647299 b1524i1=some (125,18,0) := by decide +kernel
def b1524 : Bucket HardinSingle.event := ⟨⟨22587647299,258,36,0⟩,b1524i0++b1524i1,(collect_append b1524i0 (b1524i1) b1524h0 b1524h1)⟩
def b1525 : Bucket HardinSingle.event := ⟨⟨22598909953,3,0,0⟩,[1299,1424,1849],by decide +kernel⟩
def b1526 : Bucket HardinSingle.event := ⟨⟨22600028161,5,0,0⟩,[3424,3524,3824,5049,5149],by decide +kernel⟩
def b1527 : Bucket HardinSingle.event := ⟨⟨22601072641,1,0,0⟩,[6524],by decide +kernel⟩
def b1528 : Bucket HardinSingle.event := ⟨⟨22601146369,3,0,0⟩,[2374,2449,2724],by decide +kernel⟩
def b1529 : Bucket HardinSingle.event := ⟨⟨22601146642,3,0,0⟩,[4024,4099,4299],by decide +kernel⟩
def b1530 : Bucket HardinSingle.event := ⟨⟨22601146915,2,0,0⟩,[2999,4449],by decide +kernel⟩
def b1531 : Bucket HardinSingle.event := ⟨⟨22602190849,4,0,0⟩,[3174,4574,4999,5824],by decide +kernel⟩
def b1532 : Bucket HardinSingle.event := ⟨⟨22602191377,1,0,0⟩,[5974],by decide +kernel⟩
def b1533 : Bucket HardinSingle.event := ⟨⟨22602191650,1,0,0⟩,[4624],by decide +kernel⟩
def b1534 : Bucket HardinSingle.event := ⟨⟨22602264577,1,0,0⟩,[1649],by decide +kernel⟩
def b1535 : Bucket HardinSingle.event := ⟨⟨22602264850,2,0,0⟩,[3674,5299],by decide +kernel⟩
def b1536 : Bucket HardinSingle.event := ⟨⟨22602265123,2,0,0⟩,[2599,4199],by decide +kernel⟩
def b1537 : Bucket HardinSingle.event := ⟨⟨22603309057,5,0,0⟩,[1324,1349,1874,1899,3149],by decide +kernel⟩
def b1538 : Bucket HardinSingle.event := ⟨⟨22603309330,2,0,0⟩,[3449,3849],by decide +kernel⟩
def b1539 : Bucket HardinSingle.event := ⟨⟨22603309585,2,0,0⟩,[5899,5924],by decide +kernel⟩
def b1540 : Bucket HardinSingle.event := ⟨⟨22603309858,5,0,0⟩,[1524,1724,3249,4599,4774],by decide +kernel⟩
def b1541 : Bucket HardinSingle.event := ⟨⟨22604427265,3,0,0⟩,[1294,1419,1844],by decide +kernel⟩
def b1542 : Bucket HardinSingle.event := ⟨⟨22604427538,5,0,0⟩,[3419,3519,3819,5044,5144],by decide +kernel⟩
def b1543 : Bucket HardinSingle.event := ⟨⟨22604427793,1,0,0⟩,[6519],by decide +kernel⟩
def b1544 : Bucket HardinSingle.event := ⟨⟨22604427811,9,0,0⟩,[2169,2369,2444,2719,2994,4019,4094,4294,4444],by decide +kernel⟩
def b1545 : Bucket HardinSingle.event := ⟨⟨22604428066,6,0,0⟩,[3169,4569,4619,4994,5819,5969],by decide +kernel⟩
def b1546 : Bucket HardinSingle.event := ⟨⟨22604428084,5,0,0⟩,[1644,2594,3669,4194,5294],by decide +kernel⟩
def b1547 : Bucket HardinSingle.event := ⟨⟨22604428339,14,0,0⟩,[1319,1344,1519,1719,1869,1894,3144,3244,3444,3844,4594,4769,5894,5919],by decide +kernel⟩
def b1548i0 : List ℕ := [1289,1314,1339,1414,1514,1639,1714,1839,1864,1889,2164,2364,2439,2589,2714,2989,3139,3164]
theorem b1548h0 : collect HardinSingle.event 22604428612 b1548i0=some (142,18,0) := by decide +kernel
def b1548i1 : List ℕ := [3239,3414,3439,3514,3664,3814,3839,4014,4089,4189,4289,4439,4564,4589,4614,4764,4989,5039]
theorem b1548h1 : collect HardinSingle.event 22604428612 b1548i1=some (129,18,0) := by decide +kernel
def b1548i2 : List ℕ := [5139,5289,5814,5889,5914,5964,6514]
theorem b1548h2 : collect HardinSingle.event 22604428612 b1548i2=some (52,7,0) := by decide +kernel
def b1548 : Bucket HardinSingle.event := ⟨⟨22604428612,323,43,0⟩,b1548i0++b1548i1++b1548i2,(collect_append b1548i0 (b1548i1++b1548i2) b1548h0 (collect_append b1548i1 (b1548i2) b1548h1 b1548h2))⟩
def b1549 : Bucket HardinSingle.event := ⟨⟨22821471025,3,0,0⟩,[4173,4273,4548],by decide +kernel⟩
def b1550 : Bucket HardinSingle.event := ⟨⟨22822585409,3,0,0⟩,[4168,4268,4543],by decide +kernel⟩
def b1551 : Bucket HardinSingle.event := ⟨⟨22822585681,13,3,0⟩,[4163,4263,4538],by decide +kernel⟩
def b1552 : Bucket HardinSingle.event := ⟨⟨22837133857,2,0,0⟩,[5648,5798],by decide +kernel⟩
def b1553 : Bucket HardinSingle.event := ⟨⟨22837134129,1,0,0⟩,[5698],by decide +kernel⟩
def b1554 : Bucket HardinSingle.event := ⟨⟨22838252065,2,0,0⟩,[5573,5773],by decide +kernel⟩
def b1555 : Bucket HardinSingle.event := ⟨⟨22838252338,5,0,0⟩,[2573,2698,3123,5273,5423],by decide +kernel⟩
def b1556 : Bucket HardinSingle.event := ⟨⟨22839366449,3,0,0⟩,[5643,5693,5793],by decide +kernel⟩
def b1557 : Bucket HardinSingle.event := ⟨⟨22839366722,7,0,0⟩,[2568,2693,3118,5268,5418,5568,5768],by decide +kernel⟩
def b1558 : Bucket HardinSingle.event := ⟨⟨22839366994,54,10,0⟩,[2563,2688,3113,5263,5413,5563,5638,5688,5763,5788],by decide +kernel⟩
def b1559 : Bucket HardinSingle.event := ⟨⟨22852796689,2,0,0⟩,[6348,6798],by decide +kernel⟩
def b1560 : Bucket HardinSingle.event := ⟨⟨22852796961,1,0,0⟩,[6498],by decide +kernel⟩
def b1561 : Bucket HardinSingle.event := ⟨⟨22853911073,1,0,0⟩,[6473],by decide +kernel⟩
def b1562 : Bucket HardinSingle.event := ⟨⟨22853914897,2,0,0⟩,[5198,6198],by decide +kernel⟩
def b1563 : Bucket HardinSingle.event := ⟨⟨22853915169,1,0,0⟩,[5598],by decide +kernel⟩
def b1564 : Bucket HardinSingle.event := ⟨⟨22853915170,2,0,0⟩,[2498,3073],by decide +kernel⟩
def b1565 : Bucket HardinSingle.event := ⟨⟨22853915442,2,0,0⟩,[2648,5348],by decide +kernel⟩
def b1566 : Bucket HardinSingle.event := ⟨⟨22855029281,3,0,0⟩,[5548,5748,6423],by decide +kernel⟩
def b1567 : Bucket HardinSingle.event := ⟨⟨22855029553,1,0,0⟩,[5673],by decide +kernel⟩
def g17 : List (Bucket HardinSingle.event) := [b1468,b1469,b1470,b1471,b1472,b1473,b1474,b1475,b1476,b1477,b1478,b1479,b1480,b1481,b1482,b1483,b1484,b1485,b1486,b1487,b1488,b1489,b1490,b1491,b1492,b1493,b1494,b1495,b1496,b1497,b1498,b1499,b1500,b1501,b1502,b1503,b1504,b1505,b1506,b1507,b1508,b1509,b1510,b1511,b1512,b1513,b1514,b1515,b1516,b1517,b1518,b1519,b1520,b1521,b1522,b1523,b1524,b1525,b1526,b1527,b1528,b1529,b1530,b1531,b1532,b1533,b1534,b1535,b1536,b1537,b1538,b1539,b1540,b1541,b1542,b1543,b1544,b1545,b1546,b1547,b1548,b1549,b1550,b1551,b1552,b1553,b1554,b1555,b1556,b1557,b1558,b1559,b1560,b1561,b1562,b1563,b1564,b1565,b1566,b1567]
theorem hm17 : HardinMask.cover (g17.flatMap Bucket.ids) = 0x8400040000000000000000000840000000000000000108000084000842000000000010800108400040000020000000000008000000000000000001000001084000000000000000000000108400040000000000021080000000000000000000002108001084000842000421000210800108400084200000000001080010840004210002108001000001084000421000200000108400000000040000021080010000010840008420004210000108000842000842000000000100000000000084200021080021080000000004000004210002108000000000042000421000210800008400084200042100021080010840000000000000002108001084000842000421000210800000000084200042100000000010840008420004210001084001084000000000021000210800000000084200000000000000000840008420002108002108000000000842000210800210800108400084200000000001080010840000000004210000000000084000000000021000210800108400000000042100021080000000000000004210000000001084000842000000000210800108400000000002100021080010840000000000210000000001084000842000000000210800000000004200042100021080008420008420002000000000000084000842000421000000000000000000000042100000000010840000000000000000108001084000421000421000100000000000084200021080021080000000004000004210002108000000000042000421000210800000000000000042100021080000000000000000210000000000000000842000000000210800000000004200002100000000000840008420004210002108000000000842000421000000000108400084200000000021080000000008420004210000000001084000000000021000210800108400000000002100021080010840008420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
theorem hl17 : (g17.flatMap Bucket.ids).length = 400 := by decide +kernel
end HardinVerified
namespace HardinVerified
open HistAudit
def b1568 : Bucket HardinSingle.event := ⟨⟨22855033105,2,0,0⟩,[6123,6673],by decide +kernel⟩
def b1569 : Bucket HardinSingle.event := ⟨⟨22855033378,3,0,0⟩,[2148,2923,3348],by decide +kernel⟩
def b1570 : Bucket HardinSingle.event := ⟨⟨22855033651,9,0,0⟩,[1623,1823,2073,2298,2848,3648,3798,3998,4423],by decide +kernel⟩
def b1571 : Bucket HardinSingle.event := ⟨⟨22856147489,3,0,0⟩,[6343,6493,6793],by decide +kernel⟩
def b1572 : Bucket HardinSingle.event := ⟨⟨22856147761,1,0,0⟩,[6468],by decide +kernel⟩
def b1573 : Bucket HardinSingle.event := ⟨⟨22856147762,7,0,0⟩,[2493,2643,3068,5193,5343,5593,6193],by decide +kernel⟩
def b1574 : Bucket HardinSingle.event := ⟨⟨22856148034,4,0,0⟩,[5543,5668,5743,6418],by decide +kernel⟩
def b1575 : Bucket HardinSingle.event := ⟨⟨22856148035,14,0,0⟩,[1618,1818,2068,2143,2293,2843,2918,3343,3643,3793,3993,4418,6118,6668],by decide +kernel⟩
def b1576i0 : List ℕ := [1613,1813,2063,2138,2288,2488,2638,2838,2913,3063,3338,3638,3788,3988,4413,5188,5338,5538]
theorem b1576h0 : collect HardinSingle.event 22856148307 b1576i0=some (112,18,0) := by decide +kernel
def b1576i1 : List ℕ := [5588,5663,5738,6113,6188,6338,6413,6463,6488,6663,6788]
theorem b1576h1 : collect HardinSingle.event 22856148307 b1576i1=some (69,11,0) := by decide +kernel
def b1576 : Bucket HardinSingle.event := ⟨⟨22856148307,181,29,0⟩,b1576i0++b1576i1,(collect_append b1576i0 (b1576i1) b1576h0 b1576h1)⟩
def b1577 : Bucket HardinSingle.event := ⟨⟨22868459521,3,0,0⟩,[6573,6823,6848],by decide +kernel⟩
def b1578 : Bucket HardinSingle.event := ⟨⟨22869573905,1,0,0⟩,[6773],by decide +kernel⟩
def b1579 : Bucket HardinSingle.event := ⟨⟨22869577729,5,0,0⟩,[3273,3373,3398,4648,5023],by decide +kernel⟩
def b1580 : Bucket HardinSingle.event := ⟨⟨22869578274,1,0,0⟩,[4898],by decide +kernel⟩
def b1581 : Bucket HardinSingle.event := ⟨⟨22870692113,4,0,0⟩,[6173,6248,6723,6748],by decide +kernel⟩
def b1582 : Bucket HardinSingle.event := ⟨⟨22870692385,1,0,0⟩,[6448],by decide +kernel⟩
def b1583 : Bucket HardinSingle.event := ⟨⟨22870692386,1,0,0⟩,[4873],by decide +kernel⟩
def b1584 : Bucket HardinSingle.event := ⟨⟨22870692658,1,0,0⟩,[6298],by decide +kernel⟩
def b1585 : Bucket HardinSingle.event := ⟨⟨22870695937,5,0,0⟩,[1548,1973,1998,2023,3223],by decide +kernel⟩
def b1586 : Bucket HardinSingle.event := ⟨⟨22870696210,3,0,0⟩,[3573,3923,3948],by decide +kernel⟩
def b1587 : Bucket HardinSingle.event := ⟨⟨22870696482,2,0,0⟩,[2223,2948],by decide +kernel⟩
def b1588 : Bucket HardinSingle.event := ⟨⟨22870696483,2,0,0⟩,[2798,4373],by decide +kernel⟩
def b1589 : Bucket HardinSingle.event := ⟨⟨22870696755,3,0,0⟩,[1748,2323,3723],by decide +kernel⟩
def b1590 : Bucket HardinSingle.event := ⟨⟨22871810321,5,0,0⟩,[6073,6098,6623,6648,6698],by decide +kernel⟩
def b1591 : Bucket HardinSingle.event := ⟨⟨22871810593,2,0,0⟩,[6373,6398],by decide +kernel⟩
def b1592 : Bucket HardinSingle.event := ⟨⟨22871810594,4,0,0⟩,[2123,2898,3323,4723],by decide +kernel⟩
def b1593 : Bucket HardinSingle.event := ⟨⟨22871810866,6,0,0⟩,[2523,5223,5373,5623,6223,6273],by decide +kernel⟩
def b1594 : Bucket HardinSingle.event := ⟨⟨22871814145,3,0,0⟩,[1398,1448,1948],by decide +kernel⟩
def b1595 : Bucket HardinSingle.event := ⟨⟨22871814418,5,0,0⟩,[3498,3548,3898,5123,5173],by decide +kernel⟩
def b1596 : Bucket HardinSingle.event := ⟨⟨22871814691,9,0,0⟩,[2198,2423,2473,2773,3048,4073,4123,4348,4498],by decide +kernel⟩
def b1597 : Bucket HardinSingle.event := ⟨⟨22871814964,5,0,0⟩,[1673,2623,3698,4223,5323],by decide +kernel⟩
def b1598 : Bucket HardinSingle.event := ⟨⟨22872928529,3,0,0⟩,[6568,6818,6843],by decide +kernel⟩
def b1599 : Bucket HardinSingle.event := ⟨⟨22872928801,1,0,0⟩,[6768],by decide +kernel⟩
def b1600 : Bucket HardinSingle.event := ⟨⟨22872928802,7,0,0⟩,[3268,3368,3393,4643,4893,5018,5868],by decide +kernel⟩
def b1601 : Bucket HardinSingle.event := ⟨⟨22872929074,7,0,0⟩,[4868,6168,6243,6293,6443,6718,6743],by decide +kernel⟩
def b1602 : Bucket HardinSingle.event := ⟨⟨22872929075,16,0,0⟩,[1493,1543,1743,1968,1993,2018,2218,2318,2793,2943,3218,3568,3718,3918,3943,4368],by decide +kernel⟩
def b1603 : Bucket HardinSingle.event := ⟨⟨22872929347,17,0,0⟩,[2118,2518,2893,3318,4718,5218,5368,5618,6068,6093,6218,6268,6368,6393,6618,6643,6693],by decide +kernel⟩
def b1604i0 : List ℕ := [1393,1443,1668,1943,2193,2418,2468,2618,2768,3043,3493,3543,3693,3893,4068,4118,4218,4343]
theorem b1604h0 : collect HardinSingle.event 22872929348 b1604i0=some (18,0,0) := by decide +kernel
def b1604i1 : List ℕ := [4493,5118,5168,5318]
theorem b1604h1 : collect HardinSingle.event 22872929348 b1604i1=some (4,0,0) := by decide +kernel
def b1604 : Bucket HardinSingle.event := ⟨⟨22872929348,22,0,0⟩,b1604i0++b1604i1,(collect_append b1604i0 (b1604i1) b1604h0 b1604h1)⟩
def b1605i0 : List ℕ := [1388,1438,1488,1538,1663,1738,1938,1963,1988,2013,2113,2188,2213,2313,2413,2463,2513,2613]
theorem b1605h0 : collect HardinSingle.event 22872929620 b1605i0=some (131,18,0) := by decide +kernel
def b1605i1 : List ℕ := [2763,2788,2888,2938,3038,3213,3263,3313,3363,3388,3488,3538,3563,3688,3713,3888,3913,3938]
theorem b1605h1 : collect HardinSingle.event 22872929620 b1605i1=some (125,18,0) := by decide +kernel
def b1605i2 : List ℕ := [4063,4113,4213,4338,4363,4488,4638,4713,4863,4888,5013,5113,5163,5213,5313,5363,5613,5863]
theorem b1605h2 : collect HardinSingle.event 22872929620 b1605i2=some (115,18,0) := by decide +kernel
def b1605i3 : List ℕ := [6063,6088,6163,6213,6238,6263,6288,6363,6388,6438,6563,6613,6638,6688,6713,6738,6763,6813]
theorem b1605h3 : collect HardinSingle.event 22872929620 b1605i3=some (122,18,0) := by decide +kernel
def b1605i4 : List ℕ := [6838]
theorem b1605h4 : collect HardinSingle.event 22872929620 b1605i4=some (8,1,0) := by decide +kernel
def b1605 : Bucket HardinSingle.event := ⟨⟨22872929620,501,73,0⟩,b1605i0++b1605i1++b1605i2++b1605i3++b1605i4,(collect_append b1605i0 (b1605i1++b1605i2++b1605i3++b1605i4) b1605h0 (collect_append b1605i1 (b1605i2++b1605i3++b1605i4) b1605h1 (collect_append b1605i2 (b1605i3++b1605i4) b1605h2 (collect_append b1605i3 (b1605i4) b1605h3 b1605h4))))⟩
def b1606 : Bucket HardinSingle.event := ⟨⟨22884122625,3,0,0⟩,[1298,1423,1848],by decide +kernel⟩
def b1607 : Bucket HardinSingle.event := ⟨⟨22885240833,7,0,0⟩,[3423,3523,3823,5048,5148,6048,6598],by decide +kernel⟩
def b1608 : Bucket HardinSingle.event := ⟨⟨22886354945,3,0,0⟩,[5848,6523,6548],by decide +kernel⟩
def b1609 : Bucket HardinSingle.event := ⟨⟨22886355490,1,0,0⟩,[6023],by decide +kernel⟩
def b1610 : Bucket HardinSingle.event := ⟨⟨22886359041,5,0,0⟩,[2098,2373,2448,2723,3298],by decide +kernel⟩
def b1611 : Bucket HardinSingle.event := ⟨⟨22886359314,4,0,0⟩,[4023,4098,4298,5523],by decide +kernel⟩
def b1612 : Bucket HardinSingle.event := ⟨⟨22886359587,4,0,0⟩,[2873,2998,4448,5723],by decide +kernel⟩
def b1613 : Bucket HardinSingle.event := ⟨⟨22887473153,6,0,0⟩,[1473,3173,3198,4573,4998,5823],by decide +kernel⟩
def b1614 : Bucket HardinSingle.event := ⟨⟨22887473426,2,0,0⟩,[5448,6323],by decide +kernel⟩
def b1615 : Bucket HardinSingle.event := ⟨⟨22887473698,5,0,0⟩,[4748,4798,4973,5973,5998],by decide +kernel⟩
def b1616 : Bucket HardinSingle.event := ⟨⟨22887473971,4,0,0⟩,[1698,4623,4848,5498],by decide +kernel⟩
def b1617 : Bucket HardinSingle.event := ⟨⟨22887477249,3,0,0⟩,[1598,1648,2048],by decide +kernel⟩
def b1618 : Bucket HardinSingle.event := ⟨⟨22887477522,5,0,0⟩,[3623,3673,3973,5248,5298],by decide +kernel⟩
def b1619 : Bucket HardinSingle.event := ⟨⟨22887477795,9,0,0⟩,[2273,2548,2598,2823,3098,4148,4198,4398,4523],by decide +kernel⟩
def b1620 : Bucket HardinSingle.event := ⟨⟨22887478068,5,0,0⟩,[1798,2673,3773,4248,5398],by decide +kernel⟩
def b1621 : Bucket HardinSingle.event := ⟨⟨22888591361,7,0,0⟩,[1323,1348,1373,1873,1898,1923,3148],by decide +kernel⟩
def b1622 : Bucket HardinSingle.event := ⟨⟨22888591634,7,0,0⟩,[3448,3473,3848,3873,5073,5098,6148],by decide +kernel⟩
def b1623 : Bucket HardinSingle.event := ⟨⟨22888591906,7,0,0⟩,[4673,4698,4923,4948,5898,5923,5948],by decide +kernel⟩
def b1624 : Bucket HardinSingle.event := ⟨⟨22888591907,6,0,0⟩,[2398,2748,3023,4048,4323,4473],by decide +kernel⟩
def b1625 : Bucket HardinSingle.event := ⟨⟨22888592179,14,0,0⟩,[1523,1573,1723,1773,2248,2348,2973,3248,3598,3748,4598,4773,4823,5473],by decide +kernel⟩
def b1626 : Bucket HardinSingle.event := ⟨⟨22889709569,3,0,0⟩,[1293,1418,1843],by decide +kernel⟩
def b1627 : Bucket HardinSingle.event := ⟨⟨22889709842,7,0,0⟩,[3418,3518,3818,5043,5143,6043,6593],by decide +kernel⟩
def b1628 : Bucket HardinSingle.event := ⟨⟨22889710114,4,0,0⟩,[5843,6018,6518,6543],by decide +kernel⟩
def g18 : List (Bucket HardinSingle.event) := [b1568,b1569,b1570,b1571,b1572,b1573,b1574,b1575,b1576,b1577,b1578,b1579,b1580,b1581,b1582,b1583,b1584,b1585,b1586,b1587,b1588,b1589,b1590,b1591,b1592,b1593,b1594,b1595,b1596,b1597,b1598,b1599,b1600,b1601,b1602,b1603,b1604,b1605,b1606,b1607,b1608,b1609,b1610,b1611,b1612,b1613,b1614,b1615,b1616,b1617,b1618,b1619,b1620,b1621,b1622,b1623,b1624,b1625,b1626,b1627,b1628]
theorem hm18 : HardinMask.cover (g18.flatMap Bucket.ids) = 0x108400084200002100021080010840008420004210002108001084000842000420000210800108000084000002100001080010840000420004210002108000084000800000421000210800108400084200002100021080010000008420004210002108001080000840000400000200000100000080000040000001080010800008000000000000000000084000800000000000010800000000084200002100000000000840008000004000002000001000000000000400000210800008400084200040000000000010000008420000210002108001080000842000400000200000108000084200040000020000010000008000004210002108001000000800000400000200000100000084200040000020000010840008000004000002000000000000800000421000200000100000084200040000021080010840008000004000000000001000000842000400000000000100000084200040000021080010000008000004210002000001084000842000421000200000100000084000042100020000010000008420004210002000001084000800000400000210800108400084000042100020000010000008400004210002108001084000842000400000210800100000084200040000020000010000000000004000000108001084000800000400000200000108400084200042100020000010840008000004210002108001000000800000000000200000008400084200040000000000010000008420000210002108001000000842000400000200000100000084200042100020000010000008420004210000000001084000842000400000210800100000084200042100021080010840008000004000002000001080000842000400000200000108400080000040000021080010000008420004000002000001084000800000021000200000108400084000042100020000010000008000004200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
theorem hl18 : (g18.flatMap Bucket.ids).length = 410 := by decide +kernel
end HardinVerified
namespace HardinVerified
open HistAudit
def b1629 : Bucket HardinSingle.event := ⟨⟨22889710115,14,0,0⟩,[2093,2168,2368,2443,2718,2868,2993,3293,4018,4093,4293,4443,5518,5718],by decide +kernel⟩
def b1630 : Bucket HardinSingle.event := ⟨⟨22889710387,17,0,0⟩,[1468,1693,3168,3193,4568,4618,4743,4793,4843,4968,4993,5443,5493,5818,5968,5993,6318],by decide +kernel⟩
def b1631i0 : List ℕ := [1593,1643,1793,2043,2268,2543,2593,2668,2818,3093,3618,3668,3768,3968,4143,4193,4243,4393]
theorem b1631h0 : collect HardinSingle.event 22889710388 b1631i0=some (18,0,0) := by decide +kernel
def b1631i1 : List ℕ := [4518,5243,5293,5393]
theorem b1631h1 : collect HardinSingle.event 22889710388 b1631i1=some (4,0,0) := by decide +kernel
def b1631 : Bucket HardinSingle.event := ⟨⟨22889710388,22,0,0⟩,b1631i0++b1631i1,(collect_append b1631i0 (b1631i1) b1631h0 b1631h1)⟩
def b1632i0 : List ℕ := [1318,1343,1368,1518,1568,1718,1768,1868,1893,1918,2243,2343,2393,2743,2968,3018,3143,3243]
theorem b1632h0 : collect HardinSingle.event 22889710660 b1632i0=some (18,0,0) := by decide +kernel
def b1632i1 : List ℕ := [3443,3468,3593,3743,3843,3868,4043,4318,4468,4593,4668,4693,4768,4818,4918,4943,5068,5093]
theorem b1632h1 : collect HardinSingle.event 22889710660 b1632i1=some (18,0,0) := by decide +kernel
def b1632i2 : List ℕ := [5468,5893,5918,5943,6143]
theorem b1632h2 : collect HardinSingle.event 22889710660 b1632i2=some (5,0,0) := by decide +kernel
def b1632 : Bucket HardinSingle.event := ⟨⟨22889710660,41,0,0⟩,b1632i0++b1632i1++b1632i2,(collect_append b1632i0 (b1632i1++b1632i2) b1632h0 (collect_append b1632i1 (b1632i2) b1632h1 b1632h2))⟩
def b1633i0 : List ℕ := [1288,1313,1338,1363,1413,1463,1513,1563,1588,1638,1688,1713,1763,1788,1838,1863,1888,1913]
theorem b1633h0 : collect HardinSingle.event 22889710933 b1633i0=some (139,18,0) := by decide +kernel
def b1633i1 : List ℕ := [2038,2088,2163,2238,2263,2338,2363,2388,2438,2538,2588,2663,2713,2738,2813,2863,2963,2988]
theorem b1633h1 : collect HardinSingle.event 22889710933 b1633i1=some (126,18,0) := by decide +kernel
def b1633i2 : List ℕ := [3013,3088,3138,3163,3188,3238,3288,3413,3438,3463,3513,3588,3613,3663,3738,3763,3813,3838]
theorem b1633h2 : collect HardinSingle.event 22889710933 b1633i2=some (127,18,0) := by decide +kernel
def b1633i3 : List ℕ := [3863,3963,4013,4038,4088,4138,4188,4238,4288,4313,4388,4438,4463,4513,4563,4588,4613,4663]
theorem b1633h3 : collect HardinSingle.event 22889710933 b1633i3=some (115,18,0) := by decide +kernel
def b1633i4 : List ℕ := [4688,4738,4763,4788,4813,4838,4913,4938,4963,4988,5038,5063,5088,5138,5238,5288,5388,5438]
theorem b1633h4 : collect HardinSingle.event 22889710933 b1633i4=some (122,18,0) := by decide +kernel
def b1633i5 : List ℕ := [5463,5488,5513,5713,5813,5838,5888,5913,5938,5963,5988,6013,6038,6138,6313,6513,6538,6588]
theorem b1633h5 : collect HardinSingle.event 22889710933 b1633i5=some (129,18,0) := by decide +kernel
def b1633 : Bucket HardinSingle.event := ⟨⟨22889710933,758,108,0⟩,b1633i0++b1633i1++b1633i2++b1633i3++b1633i4++b1633i5,(collect_append b1633i0 (b1633i1++b1633i2++b1633i3++b1633i4++b1633i5) b1633h0 (collect_append b1633i1 (b1633i2++b1633i3++b1633i4++b1633i5) b1633h1 (collect_append b1633i2 (b1633i3++b1633i4++b1633i5) b1633h2 (collect_append b1633i3 (b1633i4++b1633i5) b1633h3 (collect_append b1633i4 (b1633i5) b1633h4 b1633h5)))))⟩
def b1634 : Bucket HardinSingle.event := ⟨⟨22900899841,13,3,0⟩,[1297,1422,1847],by decide +kernel⟩
def b1635 : Bucket HardinSingle.event := ⟨⟨22902018049,54,10,0⟩,[3422,3522,3822,5047,5147,6047,6572,6597,6822,6847],by decide +kernel⟩
def b1636 : Bucket HardinSingle.event := ⟨⟨22903136257,77,13,0⟩,[2097,2372,2447,2722,3272,3297,3372,3397,4647,5022,5847,6522,6547],by decide +kernel⟩
def b1637 : Bucket HardinSingle.event := ⟨⟨22903136530,45,7,0⟩,[4022,4097,4297,5522,6347,6772,6797],by decide +kernel⟩
def b1638 : Bucket HardinSingle.event := ⟨⟨22903136803,47,7,0⟩,[2872,2997,4447,4897,5722,6022,6497],by decide +kernel⟩
def b1639 : Bucket HardinSingle.event := ⟨⟨22904254465,82,14,0⟩,[1472,1547,1597,1647,1972,1997,2022,2047,3172,3197,3222,4572,4997,5822],by decide +kernel⟩
def b1640 : Bucket HardinSingle.event := ⟨⟨22904254738,108,16,0⟩,[3572,3622,3672,3922,3947,3972,5197,5247,5297,5447,6172,6197,6247,6322,6722,6747],by decide +kernel⟩
def b1641i0 : List ℕ := [2222,2272,2497,2547,2597,2797,2822,2947,3072,3097,4147,4197,4372,4397,4522,4747,4797,4872]
theorem b1641h0 : collect HardinSingle.event 22904255011 b1641i0=some (131,18,0) := by decide +kernel
def b1641i1 : List ℕ := [4972,5597,5647,5797,5972,5997,6447,6472]
theorem b1641h1 : collect HardinSingle.event 22904255011 b1641i1=some (57,8,0) := by decide +kernel
def b1641 : Bucket HardinSingle.event := ⟨⟨22904255011,188,26,0⟩,b1641i0++b1641i1,(collect_append b1641i0 (b1641i1) b1641h0 b1641h1)⟩
def b1642 : Bucket HardinSingle.event := ⟨⟨22904255284,116,16,0⟩,[1697,1747,1797,2322,2647,2672,3722,3772,4247,4622,4847,5347,5397,5497,5697,6297],by decide +kernel⟩
def b1643 : Bucket HardinSingle.event := ⟨⟨22905372673,54,10,0⟩,[1322,1347,1372,1397,1447,1872,1897,1922,1947,3147],by decide +kernel⟩
def b1644i0 : List ℕ := [3447,3472,3497,3547,3847,3872,3897,5072,5097,5122,5172,6072,6097,6122,6147,6622,6647,6672]
theorem b1644h0 : collect HardinSingle.event 22905372946 b1644i0=some (117,18,0) := by decide +kernel
def b1644i1 : List ℕ := [6697]
theorem b1644h1 : collect HardinSingle.event 22905372946 b1644i1=some (6,1,0) := by decide +kernel
def b1644 : Bucket HardinSingle.event := ⟨⟨22905372946,123,19,0⟩,b1644i0++b1644i1,(collect_append b1644i0 (b1644i1) b1644h0 b1644h1)⟩
def b1645i0 : List ℕ := [2122,2147,2197,2397,2422,2472,2747,2772,2897,2922,3022,3047,3322,3347,4047,4072,4122,4322]
theorem b1645h0 : collect HardinSingle.event 22905373219 b1645i0=some (129,18,0) := by decide +kernel
def b1645i1 : List ℕ := [4347,4472,4497,4672,4697,4722,4922,4947,5547,5572,5747,5772,5897,5922,5947,6372,6397,6422]
theorem b1645h1 : collect HardinSingle.event 22905373219 b1645i1=some (129,18,0) := by decide +kernel
def b1645 : Bucket HardinSingle.event := ⟨⟨22905373219,258,36,0⟩,b1645i0++b1645i1,(collect_append b1645i0 (b1645i1) b1645h0 b1645h1)⟩
def g19 : List (Bucket HardinSingle.event) := [b1629,b1630,b1631,b1632,b1633,b1634,b1635,b1636,b1637,b1638,b1639,b1640,b1641,b1642,b1643,b1644,b1645]
theorem hm19 : HardinMask.cover (g19.flatMap Bucket.ids) = 0x80000040000020000010000008000004000002000001000000800000400000201000100000080400040200020000010000008000004000002000001000000800000442000200000000000080000000000020000010000008840004000002000001000000804000402000221000110800088400044200022100000000008040004420002000001000000800000442000200000000000080000000000020000010000008000004420002210000108000884000000000221000000000080000000000022100000000008840000000002000001000000804000400000221000110800080400040000022100011080008840004420002000001000000884000042000221000010800088400040000022100011080008000004420000210001108000000000442000200000110800088400000000022100010000008000004420002210000000000884000000000221000000000088400040000022100010000008840004420000000001108000800000400000200000110800088400040200000000011080000840004000000000001108000000000442000021000100000080000040200020000011080008840004020002000001000000800000400000221000100000008400040000022100011080008840000000002210001000000800000442000221000010800080000040000020000011080000000004420002000001000000884000442000000000110800080000000000022100000000008840000000002000001000000884000400000221000110800008400040000000000011080000840004000002000000108000800000400000221000000000088400040000020000010000008000004420002210001108000804000000000221000010800080000004200022100000000008840000000002210000108000800000042000000000110800080000040200020000011080008840004420002010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
theorem hl19 : (g19.flatMap Bucket.ids).length = 379 := by decide +kernel
end HardinVerified
namespace HardinVerified
open HistAudit
def b1646i0 : List ℕ := [1522,1572,1622,1672,1722,1772,1822,2072,2247,2297,2347,2522,2572,2622,2697,2847,2972,3122]
theorem b1646h0 : collect HardinSingle.event 22905373492 b1646i0=some (132,18,0) := by decide +kernel
def b1646i1 : List ℕ := [3247,3597,3647,3697,3747,3797,3997,4172,4222,4272,4422,4547,4597,4772,4822,5222,5272,5322]
theorem b1646h1 : collect HardinSingle.event 22905373492 b1646i1=some (138,18,0) := by decide +kernel
def b1646i2 : List ℕ := [5372,5422,5472,5622,5672,6222,6272]
theorem b1646h2 : collect HardinSingle.event 22905373492 b1646i2=some (53,7,0) := by decide +kernel
def b1646 : Bucket HardinSingle.event := ⟨⟨22905373492,323,43,0⟩,b1646i0++b1646i1++b1646i2,(collect_append b1646i0 (b1646i1++b1646i2) b1646h0 (collect_append b1646i1 (b1646i2) b1646h1 b1646h2))⟩
def b1647 : Bucket HardinSingle.event := ⟨⟨22906490881,13,3,0⟩,[1292,1417,1842],by decide +kernel⟩
def b1648 : Bucket HardinSingle.event := ⟨⟨22906491154,54,10,0⟩,[3417,3517,3817,5042,5142,6042,6567,6592,6817,6842],by decide +kernel⟩
def b1649i0 : List ℕ := [2092,2167,2367,2442,2717,2867,2992,3267,3292,3367,3392,4017,4092,4292,4442,4642,4892,5017]
theorem b1649h0 : collect HardinSingle.event 22906491427 b1649i0=some (113,18,0) := by decide +kernel
def b1649i1 : List ℕ := [5517,5717,5842,5867,6017,6342,6492,6517,6542,6767,6792]
theorem b1649h1 : collect HardinSingle.event 22906491427 b1649i1=some (68,11,0) := by decide +kernel
def b1649 : Bucket HardinSingle.event := ⟨⟨22906491427,181,29,0⟩,b1649i0++b1649i1,(collect_append b1649i0 (b1649i1) b1649h0 b1649h1)⟩
def b1650i0 : List ℕ := [1467,1492,1542,1592,1642,1692,1742,1792,1967,1992,2017,2042,2217,2267,2317,2492,2542,2592]
theorem b1650h0 : collect HardinSingle.event 22906491700 b1650i0=some (119,18,0) := by decide +kernel
def b1650i1 : List ℕ := [2642,2667,2792,2817,2942,3067,3092,3167,3192,3217,3567,3617,3667,3717,3767,3917,3942,3967]
theorem b1650h1 : collect HardinSingle.event 22906491700 b1650i1=some (125,18,0) := by decide +kernel
def b1650i2 : List ℕ := [4142,4192,4242,4367,4392,4517,4567,4617,4742,4792,4842,4867,4967,4992,5192,5242,5292,5342]
theorem b1650h2 : collect HardinSingle.event 22906491700 b1650i2=some (127,18,0) := by decide +kernel
def b1650i3 : List ℕ := [5392,5442,5492,5592,5642,5692,5792,5817,5967,5992,6167,6192,6242,6292,6317,6442,6467,6717]
theorem b1650h3 : collect HardinSingle.event 22906491700 b1650i3=some (124,18,0) := by decide +kernel
def b1650i4 : List ℕ := [6742]
theorem b1650h4 : collect HardinSingle.event 22906491700 b1650i4=some (6,1,0) := by decide +kernel
def b1650 : Bucket HardinSingle.event := ⟨⟨22906491700,501,73,0⟩,b1650i0++b1650i1++b1650i2++b1650i3++b1650i4,(collect_append b1650i0 (b1650i1++b1650i2++b1650i3++b1650i4) b1650h0 (collect_append b1650i1 (b1650i2++b1650i3++b1650i4) b1650h1 (collect_append b1650i2 (b1650i3++b1650i4) b1650h2 (collect_append b1650i3 (b1650i4) b1650h3 b1650h4))))⟩
def b1651i0 : List ℕ := [1317,1342,1367,1392,1442,1517,1567,1617,1667,1717,1767,1817,1867,1892,1917,1942,2067,2117]
theorem b1651h0 : collect HardinSingle.event 22906491973 b1651i0=some (111,18,0) := by decide +kernel
def b1651i1 : List ℕ := [2142,2192,2242,2292,2342,2392,2417,2467,2517,2567,2617,2692,2742,2767,2842,2892,2917,2967]
theorem b1651h1 : collect HardinSingle.event 22906491973 b1651i1=some (133,18,0) := by decide +kernel
def b1651i2 : List ℕ := [3017,3042,3117,3142,3242,3317,3342,3442,3467,3492,3542,3592,3642,3692,3742,3792,3842,3867]
theorem b1651h2 : collect HardinSingle.event 22906491973 b1651i2=some (125,18,0) := by decide +kernel
def b1651i3 : List ℕ := [3892,3992,4042,4067,4117,4167,4217,4267,4317,4342,4417,4467,4492,4542,4592,4667,4692,4717]
theorem b1651h3 : collect HardinSingle.event 22906491973 b1651i3=some (136,18,0) := by decide +kernel
def b1651i4 : List ℕ := [4767,4817,4917,4942,5067,5092,5117,5167,5217,5267,5317,5367,5417,5467,5542,5567,5617,5667]
theorem b1651h4 : collect HardinSingle.event 22906491973 b1651i4=some (133,18,0) := by decide +kernel
def b1651i5 : List ℕ := [5742,5767,5892,5917,5942,6067,6092,6117,6142,6217,6267,6367,6392,6417,6617,6642,6667,6692]
theorem b1651h5 : collect HardinSingle.event 22906491973 b1651i5=some (120,18,0) := by decide +kernel
def b1651 : Bucket HardinSingle.event := ⟨⟨22906491973,758,108,0⟩,b1651i0++b1651i1++b1651i2++b1651i3++b1651i4++b1651i5,(collect_append b1651i0 (b1651i1++b1651i2++b1651i3++b1651i4++b1651i5) b1651h0 (collect_append b1651i1 (b1651i2++b1651i3++b1651i4++b1651i5) b1651h1 (collect_append b1651i2 (b1651i3++b1651i4++b1651i5) b1651h2 (collect_append b1651i3 (b1651i4++b1651i5) b1651h3 (collect_append b1651i4 (b1651i5) b1651h4 b1651h5)))))⟩
def g20 : List (Bucket HardinSingle.event) := [b1646,b1647,b1648,b1649,b1650,b1651]
theorem hm20 : HardinMask.cover (g20.flatMap Bucket.ids) = 0x4000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000108000004000042000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000108000004000042000001000000800000400000200000100001080000040000420000010000108000004000042000001000010800000400004200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000420000010000108000004000002000001000000800000400000200002100000080000840000020000010000008000004000042000001000000800000400000200000100001080000040000420000010000108000004000002000001000000800000400000200002100000080000040000020000010000008000004000002000021000000800008400000200002100000080000840000020000210000008000004000002000001000000800000400000200000100000080000040000020000010000008000084000002000001000000800000400004200000100000080000040000020000010000108000004000002000001000000800008400000200000100000080000040000020000210000008000004000042000001000010800000400004200000100000080000040000020000010000008000084000002000021000000800008400000200000100000080000040000020000010000108000004000002000001000000800000400000200000100000080000040000420000010000108000004000042000001000010800000400004200000100001080000040000420000010000008000004000002000001000000800000400000200000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
theorem hl20 : (g20.flatMap Bucket.ids).length = 266 := by decide +kernel
end HardinVerified
namespace HardinVerified
open HistAudit
def b1652i0 : List ℕ := [1287,1312,1337,1362,1387,1412,1437,1462,1487,1512,1537,1562,1587,1612,1637,1662,1687,1712]
theorem b1652h0 : collect HardinSingle.event 22906492246 b1652i0=some (849,250,18) := by decide +kernel
def b1652i1 : List ℕ := [1737,1762,1787,1812,1837,1862,1887,1912,1937,1962,1987,2012,2037,2062,2087,2112,2137,2162]
theorem b1652h1 : collect HardinSingle.event 22906492246 b1652i1=some (813,245,18) := by decide +kernel
def b1652i2 : List ℕ := [2187,2212,2237,2262,2287,2312,2337,2362,2387,2412,2437,2462,2487,2512,2537,2562,2587,2612]
theorem b1652h2 : collect HardinSingle.event 22906492246 b1652i2=some (851,249,18) := by decide +kernel
def b1652i3 : List ℕ := [2637,2662,2687,2712,2737,2762,2787,2812,2837,2862,2887,2912,2937,2962,2987,3012,3037,3062]
theorem b1652h3 : collect HardinSingle.event 22906492246 b1652i3=some (794,241,18) := by decide +kernel
def b1652i4 : List ℕ := [3087,3112,3137,3162,3187,3212,3237,3262,3287,3312,3337,3362,3387,3412,3437,3462,3487,3512]
theorem b1652h4 : collect HardinSingle.event 22906492246 b1652i4=some (841,248,18) := by decide +kernel
def b1652i5 : List ℕ := [3537,3562,3587,3612,3637,3662,3687,3712,3737,3762,3787,3812,3837,3862,3887,3912,3937,3962]
theorem b1652h5 : collect HardinSingle.event 22906492246 b1652i5=some (803,242,18) := by decide +kernel
def b1652i6 : List ℕ := [3987,4012,4037,4062,4087,4112,4137,4162,4187,4212,4237,4262,4287,4312,4337,4362,4387,4412]
theorem b1652h6 : collect HardinSingle.event 22906492246 b1652i6=some (778,240,18) := by decide +kernel
def b1652i7 : List ℕ := [4437,4462,4487,4512,4537,4562,4587,4612,4637,4662,4687,4712,4737,4762,4787,4812,4837,4862]
theorem b1652h7 : collect HardinSingle.event 22906492246 b1652i7=some (806,243,18) := by decide +kernel
def b1652i8 : List ℕ := [4887,4912,4937,4962,4987,5012,5037,5062,5087,5112,5137,5162,5187,5212,5237,5262,5287,5312]
theorem b1652h8 : collect HardinSingle.event 22906492246 b1652i8=some (825,245,18) := by decide +kernel
def b1652i9 : List ℕ := [5337,5362,5387,5412,5437,5462,5487,5512,5537,5562,5587,5612,5637,5662,5687,5712,5737,5762]
theorem b1652h9 : collect HardinSingle.event 22906492246 b1652i9=some (786,241,18) := by decide +kernel
def b1652i10 : List ℕ := [5787,5812,5837,5862,5887,5912,5937,5962,5987,6012,6037,6062,6087,6112,6137,6162,6187,6212]
theorem b1652h10 : collect HardinSingle.event 22906492246 b1652i10=some (805,242,18) := by decide +kernel
def b1652i11 : List ℕ := [6237,6262,6287,6312,6337,6362,6387,6412,6437,6462,6487,6512,6537,6562,6587,6612,6637,6662]
theorem b1652h11 : collect HardinSingle.event 22906492246 b1652i11=some (770,237,18) := by decide +kernel
def b1652i12 : List ℕ := [6687,6712,6737,6762,6787,6812,6837]
theorem b1652h12 : collect HardinSingle.event 22906492246 b1652i12=some (290,91,7) := by decide +kernel
def b1652 : Bucket HardinSingle.event := ⟨⟨22906492246,10011,3014,223⟩,b1652i0++b1652i1++b1652i2++b1652i3++b1652i4++b1652i5++b1652i6++b1652i7++b1652i8++b1652i9++b1652i10++b1652i11++b1652i12,(collect_append b1652i0 (b1652i1++b1652i2++b1652i3++b1652i4++b1652i5++b1652i6++b1652i7++b1652i8++b1652i9++b1652i10++b1652i11++b1652i12) b1652h0 (collect_append b1652i1 (b1652i2++b1652i3++b1652i4++b1652i5++b1652i6++b1652i7++b1652i8++b1652i9++b1652i10++b1652i11++b1652i12) b1652h1 (collect_append b1652i2 (b1652i3++b1652i4++b1652i5++b1652i6++b1652i7++b1652i8++b1652i9++b1652i10++b1652i11++b1652i12) b1652h2 (collect_append b1652i3 (b1652i4++b1652i5++b1652i6++b1652i7++b1652i8++b1652i9++b1652i10++b1652i11++b1652i12) b1652h3 (collect_append b1652i4 (b1652i5++b1652i6++b1652i7++b1652i8++b1652i9++b1652i10++b1652i11++b1652i12) b1652h4 (collect_append b1652i5 (b1652i6++b1652i7++b1652i8++b1652i9++b1652i10++b1652i11++b1652i12) b1652h5 (collect_append b1652i6 (b1652i7++b1652i8++b1652i9++b1652i10++b1652i11++b1652i12) b1652h6 (collect_append b1652i7 (b1652i8++b1652i9++b1652i10++b1652i11++b1652i12) b1652h7 (collect_append b1652i8 (b1652i9++b1652i10++b1652i11++b1652i12) b1652h8 (collect_append b1652i9 (b1652i10++b1652i11++b1652i12) b1652h9 (collect_append b1652i10 (b1652i11++b1652i12) b1652h10 (collect_append b1652i11 (b1652i12) b1652h11 b1652h12))))))))))))⟩
def g21 : List (Bucket HardinSingle.event) := [b1652]
theorem hm21 : HardinMask.cover (g21.flatMap Bucket.ids) = 0x200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
theorem hl21 : (g21.flatMap Bucket.ids).length = 223 := by decide +kernel
end HardinVerified
#print axioms HardinVerified.g21

import OMAReductions.R_oeis_a349537_R1
import Mathlib
-- Earlier numerical checks by sarrazola and i-kacba; conjecture by Zhi-Wei Sun.
namespace Sun349537Finite
open OMA.S_oeis_a349537

def value (x : ℕ) := 33 * x^2 * (x^3+1)
def slope (x : ℕ) := 33*x*(5*x^3+2)

theorem taylor (x h : ℕ) :
    value (x+h) = value x + h*slope x + h^2 *
      (33*(10*x^3 + 10*x^2*h + 5*x*h^2 + h^3 + 1)) := by
  unfold value slope
  ring

/-- A repeated prime-power factor supplies an explicit forbidden pair whenever
the reduced derivative vanishes at the initial index. -/
theorem critical_collision {d h x : ℕ} (dh : d ∣ h) (ds : d ∣ slope x) :
    value x ≡ value (x+h) [MOD d*h] := by
  obtain ⟨c,hc⟩ := dh
  obtain ⟨b,hb⟩ := ds
  rw [taylor, hb]
  have eq : ∀ z : ℕ, value x + h*(d*b) + h^2*z = value x + (b+c*z)*(d*h) := by
    intro z
    rw [hc]
    ring
  rw [eq]
  simp [Nat.ModEq]

theorem admissible_before_critical {n d h x : ℕ} (adm : IsAdmissible n (d*h))
    (hx : 0 < x) (hh : 0 < h) (dh : d ∣ h) (ds : d ∣ slope x) : n < x+h := by
  by_contra! bad
  exact adm.2 x (x+h) hx (by omega) bad (critical_collision dh ds)

theorem square_bound {n h : ℕ} (hh : 0 < h) (adm : IsAdmissible n (h*h)) : n < 2*h := by
  have hs : h ∣ slope h := by unfold slope; exact dvd_mul_of_dvd_left (dvd_mul_left h 33) _
  simpa [two_mul] using admissible_before_critical adm hh hh (dvd_refl h) hs

theorem admissible_mono {s n m : ℕ} (hs : s ≤ n) (ha : IsAdmissible n m) :
    IsAdmissible s m :=
  ⟨ha.1, fun i j hi hij hj => ha.2 i j hi hij (hj.trans hs)⟩

/-- One pair at modulus m and one smaller successful prefix rule out m for
every prefix length, including larger lengths than the tested interval. -/
theorem exclude_modulus {m p i j : ℕ} (hp : p < m) (hi : 0 < i) (hij : i < j)
    (hit : value i ≡ value j [MOD m]) (prev : IsAdmissible (j-1) p) :
    ∀ n, ¬ IsLeast {t | IsAdmissible n t} m := by
  intro n hm
  by_cases h : j ≤ n
  · exact hm.1.2 i j hi hij h hit
  · exact (Nat.not_le_of_gt hp) (hm.2 (admissible_mono (by omega) prev))

end Sun349537Finite


namespace Sun349537Finite.Prefix
open OMA.S_oeis_a349537
def residues (m b : ℕ) : List ℕ := (List.range b).map (fun i => value (i+1) % m)
def separated (m b : ℕ) : Bool := decide (0 < m ∧ (residues m b).Nodup)
theorem sep_sound {m b : ℕ} (h : separated m b = true) : IsAdmissible b m := by
  simp only [separated, decide_eq_true_eq] at h
  refine ⟨h.1,?_⟩
  intro i j hi hij hj he
  have li : i-1 < (residues m b).length := by simp [residues]; omega
  have lj : j-1 < (residues m b).length := by simp [residues]; omega
  have ie : i-1+1 = i := by omega
  have je : j-1+1 = j := by omega
  have eq : (residues m b)[i-1] = (residues m b)[j-1] := by
    simpa [residues,ie,je,value,Nat.ModEq] using he
  have same := (h.2.getElem_inj_iff.mp eq)
  omega
def anchors : List (ℕ × ℕ) := [(4,2),(7,4),(13,9),(31,10),(41,12),(61,19),(73,20),(101,21),(137,29),(233,35),(349,54),(547,64),(859,78),(1217,87),(1439,91),(1453,92),(1567,109),(1777,128)]
private def page (t : ℕ) : ℕ := (if t < 28 then (if t < 14 then (if t < 7 then (if t < 3 then (if t < 1 then 0x20301000000020603020302020a04020301020302000000020201020503020603000000020302000000020602020301020503000000010302000000010301010302010302000000000201000000000000000000000000000000000000 else (if t < 2 then 0x50503050b08000000040603000000040702040706040603040301040302000000040a04040201040301040801040602000000040503040603040302000000040503000000030603030a04030706000000030302030603030201030201030602 else 0x61208060c03060b08060b08060c0a060603000000060302060702060b04060a09060603000000060d01060302060b06000000060a04060503060706060301060605000000050302000000050603050503050706000000050201050a04050a06)) else (if t < 5 then (if t < 4 then 0x70503070301070b08070d0107140c070601070603070706070a02070a04070702070b08070706000000070a06070605070301000000070302000000070701070603070c04000000070201000000060f0a060302060801000000060602 else 0x80701080c08000000080a04080b08080503080805080901000000080301000000080e0c08080108150c080702080602080a04080601080c03080603000000080503000000070e0a070603070801070706070302000000070a04070b04070a06) else (if t < 6 then 0x81208080503080c03080201080b08080904080e0a08140c080c0a000000080603000000080705080a02080602080a05080702000000080b04080c08080a0908110c080603000000080a01080301080d01000000080302080503080e0a else 0x80605081a0a08060308150c080b07080e0c080302080f0908140b080601080a02000000080603080706080c04080503080a06080d01080706080c06081611080801081008000000080302000000080b04080a04080805000000080a06))) else (if t < 10 then (if t < 8 then 0x90a09090a04090503090603000000090301090a01091613091704090d0109080109140c090602090601000000090b06000000090706090c08090a0209180a090a04000000081203080503080b08000000080706000000080d09080f05080a06 else (if t < 9 then 0x9130a090a04091208090b06000000090c03000000090603090b08090806000000090b08090301091e12090c0a090e0a000000090603000000090a08090705090706091309090302000000091302090c06090a04090605090b0400000009140c else 0x90702090701000000090c08090603090904000000090c04000000090b08090a0609060300000009080509190f090c08091611090d01090b04090f0a092208090b03090302091b0b091715090801000000091716090805090702091807090602)) else (if t < 12 then (if t < 11 then 0xa0d040a0a05000000090702000000090401090b0809130e09120b090c08090b08090e0a090d0909110c000000090a0609080109130b090605091004000000090301090c0309130a090b0709111009190a09030209070609050309140b091008 else 0xa11030a0a040a12080000000a05030a24190a1c170a03010a02010000000a0b080a130c0a09040a0d010a0e0a0000000a140c0a19040a0c0a0a06010a08030a18050a06030000000a19120a07060a0f030a06010a0a020000000a0602) else (if t < 13 then 0xa180e0a05030a11030a0a060a1e120a0d010000000a0e0a0a06050a0c060a06030a17130a170a0a08010000000a10080a07060a0c090000000a03020a1c120a04030a13020a0f080a0e0a0a0a040000000a0e030a0f090a12020a06030a0a06 else 0xa0b030a1a0b0a13050a0e0c0000000a1a0a0a09020a06030000000a150c0a1b120a0b070a07020a0e0c0000000a06020000000a0f090a0a040a140b0a140c0a06010a19050a0a020a0c030a05040000000a06030000000a07060a08060a0c04)))) else (if t < 21 then (if t < 17 then (if t < 15 then 0xa180a0a07010a07060a170b0a0c080a0b040a0a020a09040a180a0a08010a0a040000000a24110a0b080a14100000000a05030000000a0b080a08050a1d010000000a09010a110c0a0b010a0d010a0d090a0d010a0f050000000a0a06 else (if t < 16 then 0xa150c0a0a090000000a0a040a110c0a05030a16110a06030000000a04020a130b0a0f0a0000000a0a010a0d0a0a1a060a06030a17040a16080a0d010000000a08010a11100a140c0000000a06020a170d0a0b0a0a05030a0a090a10030a0e0a else 0xa08030a0c0b0000000a06030a08010a15130a19120a24070a20110a07050a1e170a07060a11030a13090a1b040a06020a1b0e0a0e060a0a050a13020000000a0c060000000a1e0a0a04010a06050a0c030a0b040a140a0a1a120a0c080a1808)) else (if t < 19 then (if t < 18 then 0xb180f0b130a0b11030b0a040000000b12080000000b0b060b06030b0e050b140f0b0c030000000b21150b02010b0e0a0b110d0b0b080000000b08060b09040b0a050b130c0b0e0a0b19070b03010b140c0b1e120000000a0c0a0a10030a0e0a else 0xb16110b06010b0d010b09020b0b040000000b10080000000b22080b0c090b0b030b0e0a0b03020000000b1b0b0b04030b17150b1a060b0b040000000b1b140b0a040b1a0b0b07010b08050b14030b07020b12020b18070000000b0e02) else (if t < 20 then 0xb0b060b07020b0d0a0b0a020b0a040b120d0b05040b0c080000000b06030b2a050b20180b07060b0e090b312d0b0c040b07050b09050b05030b0b080000000b0a060000000b06030b0d010b22190000000b12020b260c0b190f0b0c060b1a06 else 0xb140c0b08010b1a0b0b130b0b180f0b06050b18050b10040b1a0a0b0b070000000b06030000000b0c030b150c0b1a160b220a0b0b070000000b221a0b0e0c0b190a0b0a020b03020000000b07060b0f090b0e0a0000000b140b0000000b1404))) else (if t < 24 then (if t < 22 then 0xb13080b0d040000000b140a0b24110b37160b22100b12030b08060b0b0a0b05030b100a0000000b0b080b1a0c0b20100b1d010b120b0b25020b0c080000000b0b080b0b010b0e0a0b0e030b0d090000000b1a170b0f050b0f010000000b0a06 else (if t < 23 then 0xb08010b170b0000000b140c0b18170b19040b06020b13060000000b06010b14050b08030b0a090b18050b0a060b0b060000000b17010b180a0b1a170b0a040b07060b0b080b150d0b0c080b06010000000b0a020b22140b1e110b180a0b0a06 else 0xb1e190b13110b0e090b16060b15110b0a040000000b1a060b05030b1e190000000b06030b0d010b24190b04020b2a160000000b03010b1d080b07060b0a010b0b020b0b030b16130000000b130c0b17040b10030000000b0d010b08010b0e0a)) else (if t < 26 then (if t < 25 then 0xb19080b07060000000b18160b13090b13050b1d030b03020b2b1d0b1c120b0e060b04030000000b13020b09040b0f080b0c060b0e0a0b06010b0a040b16030b09010b06050b0e030b1f060b0f090000000b12020b1a120b06030000000b140c else 0xb0a050b180e0000000b0b080000000b11030b03010b0a060000000b1e120000000b0d010b0d0a0b0c0a0b0b040b0e0a0b17010b06050b0c0b0b0c060000000b06030000000b1d150b15130b170a0b0e0a0b0a080b150c0b1b030b0f030b1008) else (if t < 27 then 0xc0f040c130a0c130e0000000b0a040000000b1e1a0b12080b140c0000000b0b060b26010b19050b0e050b0a020b07050b0c030b110c0b2b220b21150b16060b07020b06030000000b12040b0b080b07060b14090b08060b16080b0c04 else 0xc1a170c0b030c25120c1a0b0c03020c13050c20040c1b0b0000000c17150c17150c1a0a0000000c09020000000c0b060c1b140c13100000000c17160c14050c1b120c08050c1e1b0c110d0c07020c0c080c0e0c0c18070c26210c360e0c0602))))) else (if t < 42 then (if t < 35 then (if t < 31 then (if t < 29 then 0xc0f080c1e0c0c1d040c06030c0d0a0c0c020c22190c0e0a0000000c08050c220a0c1d010c190f0c100a0c0a010c0c080000000c110c0c1d150c0f070000000c0d010c08030c140f0c0b040c0d010c16080c140f0c2b0e0c19120c22080c0a06 else (if t < 30 then 0xc221b0c120d0c07020c180a0c17060c07010000000c0e0a0c120d0c170b0c19040c0c080000000c0b040c06030c0a020c130a0c09040000000c180a0c0e090c08010000000c170c0c0a090c0e020c09050c340c0c0b040c0b080000000c2a1b else 0xc06030c130e0c17040c0c030c16080c35100c130a0000000c18070c15110c120b0c07050c11100000000c140c0c190a0c09080c150c0c06020000000c170d0c07060c0b0a0000000c05030c1e130c24160c140b0c10030c3c2a0c1008)) else (if t < 33 then (if t < 32 then 0xc0b080c150c0000000c0e0a0000000c11020c140f0c10080c14050c110c0000000c0b080c0f010c16110000000c0e060c130c0c19010c08010c04020c23010c130b0c0c0a0c10080c06050c28140000000c10040c1f0b0c0d0a0c0b070c1a06 else 0xc05040c1b0e0c0f020c0e060000000c0a050000000c13020c37160c18010c12080c0c060c150d0c1c170c0b0a0c1e0a0000000c04010c22100c0e0c0c0b080c0c030000000c130e0000000c140a0c120b0c1a120c260a0c0c080c0f050c1b16) else (if t < 34 then 0xc08030c1a060c0c0b0c18050c0f020c41250c06030c2a1d0c08010c17010c2b070c140a0c19120c340f0c261e0c14030c20110000000c0f030c08050c1e170c06010c1a060000000c11030000000c26170c1e110c1b040c1b140c0602 else 0xc0b020c110d0000000c0b080c1a0b0c1c0f0c130c0c13020c16110c09040000000c1f170c0f050c130c0c27190c0e0a0000000c19070c170b0c0f0a0c211b0c140c0000000c1e120c19040c410c0000000c0c0a0000000c10030c0c060c1202))) else (if t < 38 then (if t < 36 then 0xc180f0c13110c130a0c0e0c0c11030c2d230c0c040c0a040c201c0c221a0c12080c11100c17140c1e190c0b060c0b010c06030c0a060c170e0c24190c140f0000000c1c170c0f010c20170c14050c21150000000c02010c2a170c0e0a else (if t < 37 then 0xc110c0c04030000000c24060c220a0c1a060c140b0c0f080c180a0c26170c0e0a0c1b140000000c0a040c2a1c0c1a0b0c09010c07010c340c0c0e030000000c14030c0f090c12030c1c010c12020c2a100c18070c06030c1d120000000c0e02 else 0xc15060c2a040000000c17130c34130c06010c170a0c28170c21110c09020c0a090c0b040c1b030c170c0000000c10080c0b070c28190c18050c22080c180a0c0c090000000c0b030c13050c0e0a0c22100c03020000000c07030c1c120c1e0e)) else (if t < 40 then (if t < 39 then 0xd18170d07050d180e0d09050d0d090d05030d302c0d1a060d11030d18060000000d0a060d1e040d14120d1e120d0a060000000d0d010000000d3a2b0d0c0a0d35310d14050d12020000000d260c0d06050d241c0d41130d0c060000000c1a06 else 0xd0b060000000d07020d19050d0d0a0d27090d0a020d251f0d0a040d0c030d1e1b0d281a0d05040d0b080d0c080d16060d28110d170d0d06030000000d2a050d12040d20180d322d0d07060d19120d26020d08060d312d0000000d0c04) else (if t < 41 then 0xd1b120d220a0d07060d0b070000000d2c200d12030d221a0000000d0e0c0000000d1e0a0d26210d0a020000000d06020d1f030d3b1a0d0f040d07060000000d0f090000000d0e0a0d0a040d23180d1a120d140b0000000d1a160d140c0d1b16 else 0xd1f090d140c0d0b030d28130d21140d1a0b0d11030d130b0d13050d180f0d34090d0e0c0d10050d18050d17150d10040000000d1a0a0d370a0d0b070d09020d1d140000000d06030000000d07040d13100d0c030d360e0d150c0d240d0d1a16)))) else (if t < 49 then (if t < 45 then (if t < 43 then 0xd03010d1d010000000d120b0d100a0d25020d1d090d0c080000000d341e0d110c0d0b080d342c0d0b010000000d0e0a0d0d010d0e030d39220d0d090d310f0d210d0d0d010d1e0a0d312d0d0f050d4d010d20040d19120d0d0c0d58490d0a06 else (if t < 44 then 0xd08010d13080d21150d0f020d3b0d0d210e0d0e020d18140000000d24110d0a040d37160d0b080d22100d14110d14100d1e1a0d08060d1e0c0d0b0a0d3a2f0d05030d0a050d1e0b0d0c020d0d090000000d0b080d13110d1a0c0d14030d2010 else 0xd15060d120d0d1f180d130a0d180a0000000d1e0a0d0c090d0a040000000d07060000000d0b080d170b0d34240000000d0c080d14050d0b060d0b040d24120d10030d0a020d0e050d22140d20180d2b070d14030d180a0000000d0a06)) else (if t < 47 then (if t < 46 then 0xf08010f311e0f170b0f1d120f12050f2b210f140c0f07060f18170f09080f1a0b0000000f06020f2d1b0f1a0a0f170d0f35340000000e0b0a0000000e14050e05030e12030000000e0a090e24010e1b0c0e10030e0a060e13020e1206 else 0xf14090f23130f0c080f0f0a0000000f1d080f28140f0e0a0f240d0f0a010000000f0b020f0d0a0f0b030000000f1a060000000f21120f06030f130c0000000f17040000000f1e0e0f16080f20060f3e0c0f0d010f1e190f08010f18070f2808) else (if t < 48 then 0xf22190f1e190f150c0f33070000000f0e090f08060f16060f11020f15110f190f0f0a040000000f261f0f110c0f1a060f1d080f05030f301b0f260e0f16110f2e0d0f1c0d0f06030000000f0d010f19010f270a0f1e120f04020f130e0f2a16 else 0xf0c060f0e090f0e0a0f1c170f06010f26030f1e0a0000000f16030f04010f09010f09050f06050000000f422b0f0c030f1f060000000f18170f1a0a0f251a0f140a0f12020000000f1a120f35200f06030f12080f21080f16080f1808))) else (if t < 52 then (if t < 50 then 0x101e1710190800000010070610070210161510110310221310281f101309101b0710461a101b04101d0310120d100602000000102b1d101b0e101c12000000100e06104b26100f0c10140510050110110c101302000000100904101801101a0a else (if t < 51 then 0x102510101701100803100e0c000000100c0b10311e101f07100f02102a15000000100603000000101901100801102c0810380810151300000010170a101a17100e0a00000010240700000010150c102011101b03101d01100f03000000101008 else 0x100a05100d0110180e10130c100c0700000010130a101501101603101907102a22100a04100301100805100a0610140c101c1410180a101e12102809102e2410410c10130a100b03100d0a000000100c0a101003100b04102811100e0a)) else (if t < 54 then (if t < 53 then 0x10140f100705000000100c03103b0210110c102017102b2210241610211510100d101606100805100702100f05100e0a10171610191510110d101204104a41100b0810180a100901101c0f101409000000100806000000101608101d09100c04 else 0x100904102d0810180f100f0400000010130a00000010130e101103104f2e102b09100a0410120b10321c10201c101e1a10412410120800000010140c101714102f19100b08100b06103104102601101403101905000000100e05000000100a02) else (if t < 55 then 0x101b14102f0d10131010110c10231f000000101a0b101916101405100701101b12000000100805104013101e1b10140310110d00000010070210291d100c08101202101a06102c0a101807000000102f10101d1210360e101e17100e02 else 0x101b0b102814104902100f0c102a07100503101715102210101a0a101a0610320c104807100c03104740102e05102617100e0a))))))

def ticket (m : ℕ) : ℕ := (page (m/32) >>> (24*(m%32))) % 16777216
def anchor (m : ℕ) : ℕ × ℕ := anchors[(ticket m)/65536]?.getD (0,0)
def leftIdx (m : ℕ) : ℕ := ticket m % 256
def rightIdx (m : ℕ) : ℕ := (ticket m / 256) % 256
def quickPrime (m : ℕ) : Bool := @decide m.Prime (Nat.decidablePrime' m)
def good (m : ℕ) : Bool := decide (m ≤ 4) || quickPrime m || decide
  ((anchor m) ∈ anchors ∧ (anchor m).1 < m ∧ 0 < leftIdx m ∧ leftIdx m < rightIdx m ∧
    rightIdx m - 1 ≤ (anchor m).2 ∧ value (leftIdx m) ≡ value (rightIdx m) [MOD m])
private theorem g0 : ((List.range 32).all (fun z => good (0+z))) = true := by decide +kernel
private theorem g1 : ((List.range 32).all (fun z => good (32+z))) = true := by decide +kernel
private theorem g2 : ((List.range 32).all (fun z => good (64+z))) = true := by decide +kernel
private theorem g3 : ((List.range 32).all (fun z => good (96+z))) = true := by decide +kernel
private theorem g4 : ((List.range 32).all (fun z => good (128+z))) = true := by decide +kernel
private theorem g5 : ((List.range 32).all (fun z => good (160+z))) = true := by decide +kernel
private theorem g6 : ((List.range 32).all (fun z => good (192+z))) = true := by decide +kernel
private theorem g7 : ((List.range 32).all (fun z => good (224+z))) = true := by decide +kernel
private theorem g8 : ((List.range 32).all (fun z => good (256+z))) = true := by decide +kernel
private theorem g9 : ((List.range 32).all (fun z => good (288+z))) = true := by decide +kernel
private theorem g10 : ((List.range 32).all (fun z => good (320+z))) = true := by decide +kernel
private theorem g11 : ((List.range 32).all (fun z => good (352+z))) = true := by decide +kernel
private theorem g12 : ((List.range 32).all (fun z => good (384+z))) = true := by decide +kernel
private theorem g13 : ((List.range 32).all (fun z => good (416+z))) = true := by decide +kernel
private theorem g14 : ((List.range 32).all (fun z => good (448+z))) = true := by decide +kernel
private theorem g15 : ((List.range 32).all (fun z => good (480+z))) = true := by decide +kernel
private theorem g16 : ((List.range 32).all (fun z => good (512+z))) = true := by decide +kernel
private theorem g17 : ((List.range 32).all (fun z => good (544+z))) = true := by decide +kernel
private theorem g18 : ((List.range 32).all (fun z => good (576+z))) = true := by decide +kernel
private theorem g19 : ((List.range 32).all (fun z => good (608+z))) = true := by decide +kernel
private theorem g20 : ((List.range 32).all (fun z => good (640+z))) = true := by decide +kernel
private theorem g21 : ((List.range 32).all (fun z => good (672+z))) = true := by decide +kernel
private theorem g22 : ((List.range 32).all (fun z => good (704+z))) = true := by decide +kernel
private theorem g23 : ((List.range 32).all (fun z => good (736+z))) = true := by decide +kernel
private theorem g24 : ((List.range 32).all (fun z => good (768+z))) = true := by decide +kernel
private theorem g25 : ((List.range 32).all (fun z => good (800+z))) = true := by decide +kernel
private theorem g26 : ((List.range 32).all (fun z => good (832+z))) = true := by decide +kernel
private theorem g27 : ((List.range 32).all (fun z => good (864+z))) = true := by decide +kernel
private theorem g28 : ((List.range 32).all (fun z => good (896+z))) = true := by decide +kernel
private theorem g29 : ((List.range 32).all (fun z => good (928+z))) = true := by decide +kernel
private theorem g30 : ((List.range 32).all (fun z => good (960+z))) = true := by decide +kernel
private theorem g31 : ((List.range 32).all (fun z => good (992+z))) = true := by decide +kernel
private theorem g32 : ((List.range 32).all (fun z => good (1024+z))) = true := by decide +kernel
private theorem g33 : ((List.range 32).all (fun z => good (1056+z))) = true := by decide +kernel
private theorem g34 : ((List.range 32).all (fun z => good (1088+z))) = true := by decide +kernel
private theorem g35 : ((List.range 32).all (fun z => good (1120+z))) = true := by decide +kernel
private theorem g36 : ((List.range 32).all (fun z => good (1152+z))) = true := by decide +kernel
private theorem g37 : ((List.range 32).all (fun z => good (1184+z))) = true := by decide +kernel
private theorem g38 : ((List.range 32).all (fun z => good (1216+z))) = true := by decide +kernel
private theorem g39 : ((List.range 32).all (fun z => good (1248+z))) = true := by decide +kernel
private theorem g40 : ((List.range 32).all (fun z => good (1280+z))) = true := by decide +kernel
private theorem g41 : ((List.range 32).all (fun z => good (1312+z))) = true := by decide +kernel
private theorem g42 : ((List.range 32).all (fun z => good (1344+z))) = true := by decide +kernel
private theorem g43 : ((List.range 32).all (fun z => good (1376+z))) = true := by decide +kernel
private theorem g44 : ((List.range 32).all (fun z => good (1408+z))) = true := by decide +kernel
private theorem g45 : ((List.range 32).all (fun z => good (1440+z))) = true := by decide +kernel
private theorem g46 : ((List.range 32).all (fun z => good (1472+z))) = true := by decide +kernel
private theorem g47 : ((List.range 32).all (fun z => good (1504+z))) = true := by decide +kernel
private theorem g48 : ((List.range 32).all (fun z => good (1536+z))) = true := by decide +kernel
private theorem g49 : ((List.range 32).all (fun z => good (1568+z))) = true := by decide +kernel
private theorem g50 : ((List.range 32).all (fun z => good (1600+z))) = true := by decide +kernel
private theorem g51 : ((List.range 32).all (fun z => good (1632+z))) = true := by decide +kernel
private theorem g52 : ((List.range 32).all (fun z => good (1664+z))) = true := by decide +kernel
private theorem g53 : ((List.range 32).all (fun z => good (1696+z))) = true := by decide +kernel
private theorem g54 : ((List.range 32).all (fun z => good (1728+z))) = true := by decide +kernel
private theorem g55 : ((List.range 18).all (fun z => good (1760+z))) = true := by decide +kernel
set_option maxHeartbeats 5000000 in
private theorem good_at (m : ℕ) (hm : m < 1778) : good m = true := by
  by_cases hh28 : m < 896
  ·
    by_cases hh14 : m < 448
    ·
      by_cases hh7 : m < 224
      ·
        by_cases hh3 : m < 96
        ·
          by_cases hh1 : m < 32
          ·
            have h := List.all_eq_true.mp g0 (m-0) (List.mem_range.mpr (by omega))
            rwa [show 0 + (m-0) = m by omega] at h
          ·
            by_cases hh2 : m < 64
            ·
              have h := List.all_eq_true.mp g1 (m-32) (List.mem_range.mpr (by omega))
              rwa [show 32 + (m-32) = m by omega] at h
            ·
              have h := List.all_eq_true.mp g2 (m-64) (List.mem_range.mpr (by omega))
              rwa [show 64 + (m-64) = m by omega] at h
        ·
          by_cases hh5 : m < 160
          ·
            by_cases hh4 : m < 128
            ·
              have h := List.all_eq_true.mp g3 (m-96) (List.mem_range.mpr (by omega))
              rwa [show 96 + (m-96) = m by omega] at h
            ·
              have h := List.all_eq_true.mp g4 (m-128) (List.mem_range.mpr (by omega))
              rwa [show 128 + (m-128) = m by omega] at h
          ·
            by_cases hh6 : m < 192
            ·
              have h := List.all_eq_true.mp g5 (m-160) (List.mem_range.mpr (by omega))
              rwa [show 160 + (m-160) = m by omega] at h
            ·
              have h := List.all_eq_true.mp g6 (m-192) (List.mem_range.mpr (by omega))
              rwa [show 192 + (m-192) = m by omega] at h
      ·
        by_cases hh10 : m < 320
        ·
          by_cases hh8 : m < 256
          ·
            have h := List.all_eq_true.mp g7 (m-224) (List.mem_range.mpr (by omega))
            rwa [show 224 + (m-224) = m by omega] at h
          ·
            by_cases hh9 : m < 288
            ·
              have h := List.all_eq_true.mp g8 (m-256) (List.mem_range.mpr (by omega))
              rwa [show 256 + (m-256) = m by omega] at h
            ·
              have h := List.all_eq_true.mp g9 (m-288) (List.mem_range.mpr (by omega))
              rwa [show 288 + (m-288) = m by omega] at h
        ·
          by_cases hh12 : m < 384
          ·
            by_cases hh11 : m < 352
            ·
              have h := List.all_eq_true.mp g10 (m-320) (List.mem_range.mpr (by omega))
              rwa [show 320 + (m-320) = m by omega] at h
            ·
              have h := List.all_eq_true.mp g11 (m-352) (List.mem_range.mpr (by omega))
              rwa [show 352 + (m-352) = m by omega] at h
          ·
            by_cases hh13 : m < 416
            ·
              have h := List.all_eq_true.mp g12 (m-384) (List.mem_range.mpr (by omega))
              rwa [show 384 + (m-384) = m by omega] at h
            ·
              have h := List.all_eq_true.mp g13 (m-416) (List.mem_range.mpr (by omega))
              rwa [show 416 + (m-416) = m by omega] at h
    ·
      by_cases hh21 : m < 672
      ·
        by_cases hh17 : m < 544
        ·
          by_cases hh15 : m < 480
          ·
            have h := List.all_eq_true.mp g14 (m-448) (List.mem_range.mpr (by omega))
            rwa [show 448 + (m-448) = m by omega] at h
          ·
            by_cases hh16 : m < 512
            ·
              have h := List.all_eq_true.mp g15 (m-480) (List.mem_range.mpr (by omega))
              rwa [show 480 + (m-480) = m by omega] at h
            ·
              have h := List.all_eq_true.mp g16 (m-512) (List.mem_range.mpr (by omega))
              rwa [show 512 + (m-512) = m by omega] at h
        ·
          by_cases hh19 : m < 608
          ·
            by_cases hh18 : m < 576
            ·
              have h := List.all_eq_true.mp g17 (m-544) (List.mem_range.mpr (by omega))
              rwa [show 544 + (m-544) = m by omega] at h
            ·
              have h := List.all_eq_true.mp g18 (m-576) (List.mem_range.mpr (by omega))
              rwa [show 576 + (m-576) = m by omega] at h
          ·
            by_cases hh20 : m < 640
            ·
              have h := List.all_eq_true.mp g19 (m-608) (List.mem_range.mpr (by omega))
              rwa [show 608 + (m-608) = m by omega] at h
            ·
              have h := List.all_eq_true.mp g20 (m-640) (List.mem_range.mpr (by omega))
              rwa [show 640 + (m-640) = m by omega] at h
      ·
        by_cases hh24 : m < 768
        ·
          by_cases hh22 : m < 704
          ·
            have h := List.all_eq_true.mp g21 (m-672) (List.mem_range.mpr (by omega))
            rwa [show 672 + (m-672) = m by omega] at h
          ·
            by_cases hh23 : m < 736
            ·
              have h := List.all_eq_true.mp g22 (m-704) (List.mem_range.mpr (by omega))
              rwa [show 704 + (m-704) = m by omega] at h
            ·
              have h := List.all_eq_true.mp g23 (m-736) (List.mem_range.mpr (by omega))
              rwa [show 736 + (m-736) = m by omega] at h
        ·
          by_cases hh26 : m < 832
          ·
            by_cases hh25 : m < 800
            ·
              have h := List.all_eq_true.mp g24 (m-768) (List.mem_range.mpr (by omega))
              rwa [show 768 + (m-768) = m by omega] at h
            ·
              have h := List.all_eq_true.mp g25 (m-800) (List.mem_range.mpr (by omega))
              rwa [show 800 + (m-800) = m by omega] at h
          ·
            by_cases hh27 : m < 864
            ·
              have h := List.all_eq_true.mp g26 (m-832) (List.mem_range.mpr (by omega))
              rwa [show 832 + (m-832) = m by omega] at h
            ·
              have h := List.all_eq_true.mp g27 (m-864) (List.mem_range.mpr (by omega))
              rwa [show 864 + (m-864) = m by omega] at h
  ·
    by_cases hh42 : m < 1344
    ·
      by_cases hh35 : m < 1120
      ·
        by_cases hh31 : m < 992
        ·
          by_cases hh29 : m < 928
          ·
            have h := List.all_eq_true.mp g28 (m-896) (List.mem_range.mpr (by omega))
            rwa [show 896 + (m-896) = m by omega] at h
          ·
            by_cases hh30 : m < 960
            ·
              have h := List.all_eq_true.mp g29 (m-928) (List.mem_range.mpr (by omega))
              rwa [show 928 + (m-928) = m by omega] at h
            ·
              have h := List.all_eq_true.mp g30 (m-960) (List.mem_range.mpr (by omega))
              rwa [show 960 + (m-960) = m by omega] at h
        ·
          by_cases hh33 : m < 1056
          ·
            by_cases hh32 : m < 1024
            ·
              have h := List.all_eq_true.mp g31 (m-992) (List.mem_range.mpr (by omega))
              rwa [show 992 + (m-992) = m by omega] at h
            ·
              have h := List.all_eq_true.mp g32 (m-1024) (List.mem_range.mpr (by omega))
              rwa [show 1024 + (m-1024) = m by omega] at h
          ·
            by_cases hh34 : m < 1088
            ·
              have h := List.all_eq_true.mp g33 (m-1056) (List.mem_range.mpr (by omega))
              rwa [show 1056 + (m-1056) = m by omega] at h
            ·
              have h := List.all_eq_true.mp g34 (m-1088) (List.mem_range.mpr (by omega))
              rwa [show 1088 + (m-1088) = m by omega] at h
      ·
        by_cases hh38 : m < 1216
        ·
          by_cases hh36 : m < 1152
          ·
            have h := List.all_eq_true.mp g35 (m-1120) (List.mem_range.mpr (by omega))
            rwa [show 1120 + (m-1120) = m by omega] at h
          ·
            by_cases hh37 : m < 1184
            ·
              have h := List.all_eq_true.mp g36 (m-1152) (List.mem_range.mpr (by omega))
              rwa [show 1152 + (m-1152) = m by omega] at h
            ·
              have h := List.all_eq_true.mp g37 (m-1184) (List.mem_range.mpr (by omega))
              rwa [show 1184 + (m-1184) = m by omega] at h
        ·
          by_cases hh40 : m < 1280
          ·
            by_cases hh39 : m < 1248
            ·
              have h := List.all_eq_true.mp g38 (m-1216) (List.mem_range.mpr (by omega))
              rwa [show 1216 + (m-1216) = m by omega] at h
            ·
              have h := List.all_eq_true.mp g39 (m-1248) (List.mem_range.mpr (by omega))
              rwa [show 1248 + (m-1248) = m by omega] at h
          ·
            by_cases hh41 : m < 1312
            ·
              have h := List.all_eq_true.mp g40 (m-1280) (List.mem_range.mpr (by omega))
              rwa [show 1280 + (m-1280) = m by omega] at h
            ·
              have h := List.all_eq_true.mp g41 (m-1312) (List.mem_range.mpr (by omega))
              rwa [show 1312 + (m-1312) = m by omega] at h
    ·
      by_cases hh49 : m < 1568
      ·
        by_cases hh45 : m < 1440
        ·
          by_cases hh43 : m < 1376
          ·
            have h := List.all_eq_true.mp g42 (m-1344) (List.mem_range.mpr (by omega))
            rwa [show 1344 + (m-1344) = m by omega] at h
          ·
            by_cases hh44 : m < 1408
            ·
              have h := List.all_eq_true.mp g43 (m-1376) (List.mem_range.mpr (by omega))
              rwa [show 1376 + (m-1376) = m by omega] at h
            ·
              have h := List.all_eq_true.mp g44 (m-1408) (List.mem_range.mpr (by omega))
              rwa [show 1408 + (m-1408) = m by omega] at h
        ·
          by_cases hh47 : m < 1504
          ·
            by_cases hh46 : m < 1472
            ·
              have h := List.all_eq_true.mp g45 (m-1440) (List.mem_range.mpr (by omega))
              rwa [show 1440 + (m-1440) = m by omega] at h
            ·
              have h := List.all_eq_true.mp g46 (m-1472) (List.mem_range.mpr (by omega))
              rwa [show 1472 + (m-1472) = m by omega] at h
          ·
            by_cases hh48 : m < 1536
            ·
              have h := List.all_eq_true.mp g47 (m-1504) (List.mem_range.mpr (by omega))
              rwa [show 1504 + (m-1504) = m by omega] at h
            ·
              have h := List.all_eq_true.mp g48 (m-1536) (List.mem_range.mpr (by omega))
              rwa [show 1536 + (m-1536) = m by omega] at h
      ·
        by_cases hh52 : m < 1664
        ·
          by_cases hh50 : m < 1600
          ·
            have h := List.all_eq_true.mp g49 (m-1568) (List.mem_range.mpr (by omega))
            rwa [show 1568 + (m-1568) = m by omega] at h
          ·
            by_cases hh51 : m < 1632
            ·
              have h := List.all_eq_true.mp g50 (m-1600) (List.mem_range.mpr (by omega))
              rwa [show 1600 + (m-1600) = m by omega] at h
            ·
              have h := List.all_eq_true.mp g51 (m-1632) (List.mem_range.mpr (by omega))
              rwa [show 1632 + (m-1632) = m by omega] at h
        ·
          by_cases hh54 : m < 1728
          ·
            by_cases hh53 : m < 1696
            ·
              have h := List.all_eq_true.mp g52 (m-1664) (List.mem_range.mpr (by omega))
              rwa [show 1664 + (m-1664) = m by omega] at h
            ·
              have h := List.all_eq_true.mp g53 (m-1696) (List.mem_range.mpr (by omega))
              rwa [show 1696 + (m-1696) = m by omega] at h
          ·
            by_cases hh55 : m < 1760
            ·
              have h := List.all_eq_true.mp g54 (m-1728) (List.mem_range.mpr (by omega))
              rwa [show 1728 + (m-1728) = m by omega] at h
            ·
              have h := List.all_eq_true.mp g55 (m-1760) (List.mem_range.mpr (by omega))
              rwa [show 1760 + (m-1760) = m by omega] at h

private theorem anchors_ok : anchors.all (fun a => separated a.1 a.2) = true := by decide +kernel
theorem bounded {n m : ℕ} (hn : 2 < n) (hn' : n ≤ 128)
    (hm : IsLeast {t | IsAdmissible n t} m) : m.Prime := by
  have ok : ∀ a ∈ anchors, IsAdmissible a.2 a.1 :=
    fun a ha => sep_sound (List.all_eq_true.mp anchors_ok a ha)
  have last := ok (1777,128) (by decide +kernel)
  have bound : m ≤ 1777 := hm.2 (admissible_mono hn' last)
  have hg := good_at m (by omega)
  simp only [good,quickPrime,Bool.or_eq_true,decide_eq_true_eq] at hg
  rcases hg with (small | prime) | ⟨ha,hp,hi,hij,hb,hit⟩
  · have cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · exact False.elim ((by omega : ¬ 0 < 0) hm.1.1)
    · exact False.elim (hm.1.2 1 2 (by decide) (by decide) (by omega) (by decide +kernel))
    · decide
    · decide
    · exact False.elim (hm.1.2 2 3 (by decide) (by decide) (by omega) (by decide +kernel))
  · exact prime
  · exact False.elim (exclude_modulus hp hi hij hit (admissible_mono hb (ok _ ha)) n hm)
end Sun349537Finite.Prefix

theorem OMA.solution : OMA.R_oeis_a349537_R1.H1 := by
  intro n m hn hb hm
  exact Sun349537Finite.Prefix.bounded hn hb hm

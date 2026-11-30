import DeepCert00
import DeepCert01
import DeepCert02
import DeepCert03
import DeepCert04
import DeepCert05
import DeepCert06
import DeepCert07
import DeepCert08
import DeepCert09
import DeepCert10
namespace ReversalSixes.Deep
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private def allHeads : List Head := [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55,h56,h57,h58,h59,h60,h61,h62,h63,h64,h65,h66,h67,h68,h69,h70,h71,h72,h73,h74,h75,h76,h77,h78,h79,h80,h81,h82,h83,h84,h85,h86,h87,h88,h89,h90,h91,h92,h93,h94,h95,h96,h97,h98,h99,h100,h101,h102,h103,h104,h105,h106,h107,h108,h109,h110,h111,h112,h113,h114,h115,h116,h117,h118,h119,h120,h121,h122]
private theorem heads_eq : heads 26 = allHeads := by decide +kernel
private def Dead (h : Head) : Prop := ¬ Trace h 174 1 ⟨0,0,0,0⟩
private theorem next_dead {h : Head} {xs : List Head} (p : Dead h) (q : ∀ x∈xs, Dead x) : ∀ x∈h::xs, Dead x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | tail
  · exact p
  · exact q x tail
private theorem all_dead : ∀ h ∈ allHeads, Dead h :=
  next_dead no0 (next_dead no1 (next_dead no2 (next_dead no3 (next_dead no4 (next_dead no5 (next_dead no6 (next_dead no7 (next_dead no8 (next_dead no9 (next_dead no10 (next_dead no11 (next_dead no12 (next_dead no13 (next_dead no14 (next_dead no15 (next_dead no16 (next_dead no17 (next_dead no18 (next_dead no19 (next_dead no20 (next_dead no21 (next_dead no22 (next_dead no23 (next_dead no24 (next_dead no25 (next_dead no26 (next_dead no27 (next_dead no28 (next_dead no29 (next_dead no30 (next_dead no31 (next_dead no32 (next_dead no33 (next_dead no34 (next_dead no35 (next_dead no36 (next_dead no37 (next_dead no38 (next_dead no39 (next_dead no40 (next_dead no41 (next_dead no42 (next_dead no43 (next_dead no44 (next_dead no45 (next_dead no46 (next_dead no47 (next_dead no48 (next_dead no49 (next_dead no50 (next_dead no51 (next_dead no52 (next_dead no53 (next_dead no54 (next_dead no55 (next_dead no56 (next_dead no57 (next_dead no58 (next_dead no59 (next_dead no60 (next_dead no61 (next_dead no62 (next_dead no63 (next_dead no64 (next_dead no65 (next_dead no66 (next_dead no67 (next_dead no68 (next_dead no69 (next_dead no70 (next_dead no71 (next_dead no72 (next_dead no73 (next_dead no74 (next_dead no75 (next_dead no76 (next_dead no77 (next_dead no78 (next_dead no79 (next_dead no80 (next_dead no81 (next_dead no82 (next_dead no83 (next_dead no84 (next_dead no85 (next_dead no86 (next_dead no87 (next_dead no88 (next_dead no89 (next_dead no90 (next_dead no91 (next_dead no92 (next_dead no93 (next_dead no94 (next_dead no95 (next_dead no96 (next_dead no97 (next_dead no98 (next_dead no99 (next_dead no100 (next_dead no101 (next_dead no102 (next_dead no103 (next_dead no104 (next_dead no105 (next_dead no106 (next_dead no107 (next_dead no108 (next_dead no109 (next_dead no110 (next_dead no111 (next_dead no112 (next_dead no113 (next_dead no114 (next_dead no115 (next_dead no116 (next_dead no117 (next_dead no118 (next_dead no119 (next_dead no120 (next_dead no121 (next_dead no122 (by simp)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem no_exception_after_complete_cut {h : Head} (hp : Pure 26 h) : ¬ Trace h 174 1 ⟨0,0,0,0⟩ := by
  have mem := pure_mem hp
  rw [heads_eq] at mem
  exact all_dead h mem
#print axioms no_exception_after_complete_cut
end ReversalSixes.Deep

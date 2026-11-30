import HistTreeData
import HistWitness
namespace HardinShapeCert
open HardinLattice Finset
theorem test0_0 : goodNext tree1 false s0_0 := by decide +kernel
theorem nextTree0_0 : ∀ s ∈ t0_0.items, (goodNext tree1 false) s := allNode _ test0_0 (allEmpty (goodNext tree1 false)) (allEmpty (goodNext tree1 false))
theorem next0 : ∀ s∈tree0.items,goodNext tree1 false s := nextTree0_0
theorem test1_0 : goodNext tree2 false s1_0 := by decide +kernel
theorem test1_1 : goodNext tree2 false s1_1 := by decide +kernel
theorem test1_2 : goodNext tree2 false s1_2 := by decide +kernel
theorem test1_3 : goodNext tree2 false s1_3 := by decide +kernel
theorem test1_4 : goodNext tree2 false s1_4 := by decide +kernel
theorem test1_5 : goodNext tree2 false s1_5 := by decide +kernel
theorem nextTree1_0 : ∀ s ∈ t1_0.items, (goodNext tree2 false) s := allNode _ test1_0 (allEmpty (goodNext tree2 false)) (allEmpty (goodNext tree2 false))
theorem nextTree1_2 : ∀ s ∈ t1_2.items, (goodNext tree2 false) s := allNode _ test1_2 (allEmpty (goodNext tree2 false)) (allEmpty (goodNext tree2 false))
theorem nextTree1_1 : ∀ s ∈ t1_1.items, (goodNext tree2 false) s := allNode _ test1_1 nextTree1_0 nextTree1_2
theorem nextTree1_4 : ∀ s ∈ t1_4.items, (goodNext tree2 false) s := allNode _ test1_4 (allEmpty (goodNext tree2 false)) (allEmpty (goodNext tree2 false))
theorem nextTree1_5 : ∀ s ∈ t1_5.items, (goodNext tree2 false) s := allNode _ test1_5 nextTree1_4 (allEmpty (goodNext tree2 false))
theorem nextTree1_3 : ∀ s ∈ t1_3.items, (goodNext tree2 false) s := allNode _ test1_3 nextTree1_1 nextTree1_5
theorem next1 : ∀ s∈tree1.items,goodNext tree2 false s := nextTree1_3
theorem filter1_0 : (fun s => paired s → tree4.has s (stamp s)=true) s1_0 := by decide +kernel
theorem filter1_1 : (fun s => paired s → tree4.has s (stamp s)=true) s1_1 := by decide +kernel
theorem filter1_2 : (fun s => paired s → tree4.has s (stamp s)=true) s1_2 := by decide +kernel
theorem filter1_3 : (fun s => paired s → tree4.has s (stamp s)=true) s1_3 := by decide +kernel
theorem filter1_4 : (fun s => paired s → tree4.has s (stamp s)=true) s1_4 := by decide +kernel
theorem filter1_5 : (fun s => paired s → tree4.has s (stamp s)=true) s1_5 := by decide +kernel
theorem filterTree1_0 : ∀ s ∈ t1_0.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter1_0 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree1_2 : ∀ s ∈ t1_2.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter1_2 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree1_1 : ∀ s ∈ t1_1.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter1_1 filterTree1_0 filterTree1_2
theorem filterTree1_4 : ∀ s ∈ t1_4.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter1_4 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree1_5 : ∀ s ∈ t1_5.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter1_5 filterTree1_4 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree1_3 : ∀ s ∈ t1_3.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter1_3 filterTree1_1 filterTree1_5
theorem pass1 : ∀ s∈tree1.items, paired s → tree4.has s (stamp s)=true := filterTree1_3
theorem test2_0 : goodNext tree3 false s2_0 := by decide +kernel
theorem test2_1 : goodNext tree3 false s2_1 := by decide +kernel
theorem test2_2 : goodNext tree3 false s2_2 := by decide +kernel
theorem test2_3 : goodNext tree3 false s2_3 := by decide +kernel
theorem test2_4 : goodNext tree3 false s2_4 := by decide +kernel
theorem test2_5 : goodNext tree3 false s2_5 := by decide +kernel
theorem test2_6 : goodNext tree3 false s2_6 := by decide +kernel
theorem test2_7 : goodNext tree3 false s2_7 := by decide +kernel
theorem test2_8 : goodNext tree3 false s2_8 := by decide +kernel
theorem test2_9 : goodNext tree3 false s2_9 := by decide +kernel
theorem test2_10 : goodNext tree3 false s2_10 := by decide +kernel
theorem test2_11 : goodNext tree3 false s2_11 := by decide +kernel
theorem test2_12 : goodNext tree3 false s2_12 := by decide +kernel
theorem test2_13 : goodNext tree3 false s2_13 := by decide +kernel
theorem test2_14 : goodNext tree3 false s2_14 := by decide +kernel
theorem test2_15 : goodNext tree3 false s2_15 := by decide +kernel
theorem test2_16 : goodNext tree3 false s2_16 := by decide +kernel
theorem test2_17 : goodNext tree3 false s2_17 := by decide +kernel
theorem test2_18 : goodNext tree3 false s2_18 := by decide +kernel
theorem test2_19 : goodNext tree3 false s2_19 := by decide +kernel
theorem test2_20 : goodNext tree3 false s2_20 := by decide +kernel
theorem test2_21 : goodNext tree3 false s2_21 := by decide +kernel
theorem test2_22 : goodNext tree3 false s2_22 := by decide +kernel
theorem test2_23 : goodNext tree3 false s2_23 := by decide +kernel
theorem test2_24 : goodNext tree3 false s2_24 := by decide +kernel
theorem test2_25 : goodNext tree3 false s2_25 := by decide +kernel
theorem test2_26 : goodNext tree3 false s2_26 := by decide +kernel
theorem test2_27 : goodNext tree3 false s2_27 := by decide +kernel
theorem test2_28 : goodNext tree3 false s2_28 := by decide +kernel
theorem test2_29 : goodNext tree3 false s2_29 := by decide +kernel
theorem test2_30 : goodNext tree3 false s2_30 := by decide +kernel
theorem test2_31 : goodNext tree3 false s2_31 := by decide +kernel
theorem test2_32 : goodNext tree3 false s2_32 := by decide +kernel
theorem test2_33 : goodNext tree3 false s2_33 := by decide +kernel
theorem test2_34 : goodNext tree3 false s2_34 := by decide +kernel
theorem test2_35 : goodNext tree3 false s2_35 := by decide +kernel
theorem test2_36 : goodNext tree3 false s2_36 := by decide +kernel
theorem test2_37 : goodNext tree3 false s2_37 := by decide +kernel
theorem test2_38 : goodNext tree3 false s2_38 := by decide +kernel
theorem test2_39 : goodNext tree3 false s2_39 := by decide +kernel
theorem test2_40 : goodNext tree3 false s2_40 := by decide +kernel
theorem test2_41 : goodNext tree3 false s2_41 := by decide +kernel
theorem test2_42 : goodNext tree3 false s2_42 := by decide +kernel
theorem test2_43 : goodNext tree3 false s2_43 := by decide +kernel
theorem test2_44 : goodNext tree3 false s2_44 := by decide +kernel
theorem test2_45 : goodNext tree3 false s2_45 := by decide +kernel
theorem nextTree2_0 : ∀ s ∈ t2_0.items, (goodNext tree3 false) s := allNode _ test2_0 (allEmpty (goodNext tree3 false)) (allEmpty (goodNext tree3 false))
theorem nextTree2_1 : ∀ s ∈ t2_1.items, (goodNext tree3 false) s := allNode _ test2_1 nextTree2_0 (allEmpty (goodNext tree3 false))
theorem nextTree2_3 : ∀ s ∈ t2_3.items, (goodNext tree3 false) s := allNode _ test2_3 (allEmpty (goodNext tree3 false)) (allEmpty (goodNext tree3 false))
theorem nextTree2_4 : ∀ s ∈ t2_4.items, (goodNext tree3 false) s := allNode _ test2_4 nextTree2_3 (allEmpty (goodNext tree3 false))
theorem nextTree2_2 : ∀ s ∈ t2_2.items, (goodNext tree3 false) s := allNode _ test2_2 nextTree2_1 nextTree2_4
theorem nextTree2_6 : ∀ s ∈ t2_6.items, (goodNext tree3 false) s := allNode _ test2_6 (allEmpty (goodNext tree3 false)) (allEmpty (goodNext tree3 false))
theorem nextTree2_7 : ∀ s ∈ t2_7.items, (goodNext tree3 false) s := allNode _ test2_7 nextTree2_6 (allEmpty (goodNext tree3 false))
theorem nextTree2_9 : ∀ s ∈ t2_9.items, (goodNext tree3 false) s := allNode _ test2_9 (allEmpty (goodNext tree3 false)) (allEmpty (goodNext tree3 false))
theorem nextTree2_10 : ∀ s ∈ t2_10.items, (goodNext tree3 false) s := allNode _ test2_10 nextTree2_9 (allEmpty (goodNext tree3 false))
theorem nextTree2_8 : ∀ s ∈ t2_8.items, (goodNext tree3 false) s := allNode _ test2_8 nextTree2_7 nextTree2_10
theorem nextTree2_5 : ∀ s ∈ t2_5.items, (goodNext tree3 false) s := allNode _ test2_5 nextTree2_2 nextTree2_8
theorem nextTree2_12 : ∀ s ∈ t2_12.items, (goodNext tree3 false) s := allNode _ test2_12 (allEmpty (goodNext tree3 false)) (allEmpty (goodNext tree3 false))
theorem nextTree2_13 : ∀ s ∈ t2_13.items, (goodNext tree3 false) s := allNode _ test2_13 nextTree2_12 (allEmpty (goodNext tree3 false))
theorem nextTree2_15 : ∀ s ∈ t2_15.items, (goodNext tree3 false) s := allNode _ test2_15 (allEmpty (goodNext tree3 false)) (allEmpty (goodNext tree3 false))
theorem nextTree2_16 : ∀ s ∈ t2_16.items, (goodNext tree3 false) s := allNode _ test2_16 nextTree2_15 (allEmpty (goodNext tree3 false))
theorem nextTree2_14 : ∀ s ∈ t2_14.items, (goodNext tree3 false) s := allNode _ test2_14 nextTree2_13 nextTree2_16
theorem nextTree2_18 : ∀ s ∈ t2_18.items, (goodNext tree3 false) s := allNode _ test2_18 (allEmpty (goodNext tree3 false)) (allEmpty (goodNext tree3 false))
theorem nextTree2_19 : ∀ s ∈ t2_19.items, (goodNext tree3 false) s := allNode _ test2_19 nextTree2_18 (allEmpty (goodNext tree3 false))
theorem nextTree2_21 : ∀ s ∈ t2_21.items, (goodNext tree3 false) s := allNode _ test2_21 (allEmpty (goodNext tree3 false)) (allEmpty (goodNext tree3 false))
theorem nextTree2_22 : ∀ s ∈ t2_22.items, (goodNext tree3 false) s := allNode _ test2_22 nextTree2_21 (allEmpty (goodNext tree3 false))
theorem nextTree2_20 : ∀ s ∈ t2_20.items, (goodNext tree3 false) s := allNode _ test2_20 nextTree2_19 nextTree2_22
theorem nextTree2_17 : ∀ s ∈ t2_17.items, (goodNext tree3 false) s := allNode _ test2_17 nextTree2_14 nextTree2_20
theorem nextTree2_11 : ∀ s ∈ t2_11.items, (goodNext tree3 false) s := allNode _ test2_11 nextTree2_5 nextTree2_17
theorem nextTree2_24 : ∀ s ∈ t2_24.items, (goodNext tree3 false) s := allNode _ test2_24 (allEmpty (goodNext tree3 false)) (allEmpty (goodNext tree3 false))
theorem nextTree2_25 : ∀ s ∈ t2_25.items, (goodNext tree3 false) s := allNode _ test2_25 nextTree2_24 (allEmpty (goodNext tree3 false))
theorem nextTree2_27 : ∀ s ∈ t2_27.items, (goodNext tree3 false) s := allNode _ test2_27 (allEmpty (goodNext tree3 false)) (allEmpty (goodNext tree3 false))
theorem nextTree2_28 : ∀ s ∈ t2_28.items, (goodNext tree3 false) s := allNode _ test2_28 nextTree2_27 (allEmpty (goodNext tree3 false))
theorem nextTree2_26 : ∀ s ∈ t2_26.items, (goodNext tree3 false) s := allNode _ test2_26 nextTree2_25 nextTree2_28
theorem nextTree2_30 : ∀ s ∈ t2_30.items, (goodNext tree3 false) s := allNode _ test2_30 (allEmpty (goodNext tree3 false)) (allEmpty (goodNext tree3 false))
theorem nextTree2_31 : ∀ s ∈ t2_31.items, (goodNext tree3 false) s := allNode _ test2_31 nextTree2_30 (allEmpty (goodNext tree3 false))
theorem nextTree2_33 : ∀ s ∈ t2_33.items, (goodNext tree3 false) s := allNode _ test2_33 (allEmpty (goodNext tree3 false)) (allEmpty (goodNext tree3 false))
theorem nextTree2_34 : ∀ s ∈ t2_34.items, (goodNext tree3 false) s := allNode _ test2_34 nextTree2_33 (allEmpty (goodNext tree3 false))
theorem nextTree2_32 : ∀ s ∈ t2_32.items, (goodNext tree3 false) s := allNode _ test2_32 nextTree2_31 nextTree2_34
theorem nextTree2_29 : ∀ s ∈ t2_29.items, (goodNext tree3 false) s := allNode _ test2_29 nextTree2_26 nextTree2_32
theorem nextTree2_36 : ∀ s ∈ t2_36.items, (goodNext tree3 false) s := allNode _ test2_36 (allEmpty (goodNext tree3 false)) (allEmpty (goodNext tree3 false))
theorem nextTree2_37 : ∀ s ∈ t2_37.items, (goodNext tree3 false) s := allNode _ test2_37 nextTree2_36 (allEmpty (goodNext tree3 false))
theorem nextTree2_39 : ∀ s ∈ t2_39.items, (goodNext tree3 false) s := allNode _ test2_39 (allEmpty (goodNext tree3 false)) (allEmpty (goodNext tree3 false))
theorem nextTree2_40 : ∀ s ∈ t2_40.items, (goodNext tree3 false) s := allNode _ test2_40 nextTree2_39 (allEmpty (goodNext tree3 false))
theorem nextTree2_38 : ∀ s ∈ t2_38.items, (goodNext tree3 false) s := allNode _ test2_38 nextTree2_37 nextTree2_40
theorem nextTree2_42 : ∀ s ∈ t2_42.items, (goodNext tree3 false) s := allNode _ test2_42 (allEmpty (goodNext tree3 false)) (allEmpty (goodNext tree3 false))
theorem nextTree2_43 : ∀ s ∈ t2_43.items, (goodNext tree3 false) s := allNode _ test2_43 nextTree2_42 (allEmpty (goodNext tree3 false))
theorem nextTree2_45 : ∀ s ∈ t2_45.items, (goodNext tree3 false) s := allNode _ test2_45 (allEmpty (goodNext tree3 false)) (allEmpty (goodNext tree3 false))
theorem nextTree2_44 : ∀ s ∈ t2_44.items, (goodNext tree3 false) s := allNode _ test2_44 nextTree2_43 nextTree2_45
theorem nextTree2_41 : ∀ s ∈ t2_41.items, (goodNext tree3 false) s := allNode _ test2_41 nextTree2_38 nextTree2_44
theorem nextTree2_35 : ∀ s ∈ t2_35.items, (goodNext tree3 false) s := allNode _ test2_35 nextTree2_29 nextTree2_41
theorem nextTree2_23 : ∀ s ∈ t2_23.items, (goodNext tree3 false) s := allNode _ test2_23 nextTree2_11 nextTree2_35
theorem next2 : ∀ s∈tree2.items,goodNext tree3 false s := nextTree2_23
theorem filter2_0 : (fun s => paired s → tree4.has s (stamp s)=true) s2_0 := by decide +kernel
theorem filter2_1 : (fun s => paired s → tree4.has s (stamp s)=true) s2_1 := by decide +kernel
theorem filter2_2 : (fun s => paired s → tree4.has s (stamp s)=true) s2_2 := by decide +kernel
theorem filter2_3 : (fun s => paired s → tree4.has s (stamp s)=true) s2_3 := by decide +kernel
theorem filter2_4 : (fun s => paired s → tree4.has s (stamp s)=true) s2_4 := by decide +kernel
theorem filter2_5 : (fun s => paired s → tree4.has s (stamp s)=true) s2_5 := by decide +kernel
theorem filter2_6 : (fun s => paired s → tree4.has s (stamp s)=true) s2_6 := by decide +kernel
theorem filter2_7 : (fun s => paired s → tree4.has s (stamp s)=true) s2_7 := by decide +kernel
theorem filter2_8 : (fun s => paired s → tree4.has s (stamp s)=true) s2_8 := by decide +kernel
theorem filter2_9 : (fun s => paired s → tree4.has s (stamp s)=true) s2_9 := by decide +kernel
theorem filter2_10 : (fun s => paired s → tree4.has s (stamp s)=true) s2_10 := by decide +kernel
theorem filter2_11 : (fun s => paired s → tree4.has s (stamp s)=true) s2_11 := by decide +kernel
theorem filter2_12 : (fun s => paired s → tree4.has s (stamp s)=true) s2_12 := by decide +kernel
theorem filter2_13 : (fun s => paired s → tree4.has s (stamp s)=true) s2_13 := by decide +kernel
theorem filter2_14 : (fun s => paired s → tree4.has s (stamp s)=true) s2_14 := by decide +kernel
theorem filter2_15 : (fun s => paired s → tree4.has s (stamp s)=true) s2_15 := by decide +kernel
theorem filter2_16 : (fun s => paired s → tree4.has s (stamp s)=true) s2_16 := by decide +kernel
theorem filter2_17 : (fun s => paired s → tree4.has s (stamp s)=true) s2_17 := by decide +kernel
theorem filter2_18 : (fun s => paired s → tree4.has s (stamp s)=true) s2_18 := by decide +kernel
theorem filter2_19 : (fun s => paired s → tree4.has s (stamp s)=true) s2_19 := by decide +kernel
theorem filter2_20 : (fun s => paired s → tree4.has s (stamp s)=true) s2_20 := by decide +kernel
theorem filter2_21 : (fun s => paired s → tree4.has s (stamp s)=true) s2_21 := by decide +kernel
theorem filter2_22 : (fun s => paired s → tree4.has s (stamp s)=true) s2_22 := by decide +kernel
theorem filter2_23 : (fun s => paired s → tree4.has s (stamp s)=true) s2_23 := by decide +kernel
theorem filter2_24 : (fun s => paired s → tree4.has s (stamp s)=true) s2_24 := by decide +kernel
theorem filter2_25 : (fun s => paired s → tree4.has s (stamp s)=true) s2_25 := by decide +kernel
theorem filter2_26 : (fun s => paired s → tree4.has s (stamp s)=true) s2_26 := by decide +kernel
theorem filter2_27 : (fun s => paired s → tree4.has s (stamp s)=true) s2_27 := by decide +kernel
theorem filter2_28 : (fun s => paired s → tree4.has s (stamp s)=true) s2_28 := by decide +kernel
theorem filter2_29 : (fun s => paired s → tree4.has s (stamp s)=true) s2_29 := by decide +kernel
theorem filter2_30 : (fun s => paired s → tree4.has s (stamp s)=true) s2_30 := by decide +kernel
theorem filter2_31 : (fun s => paired s → tree4.has s (stamp s)=true) s2_31 := by decide +kernel
theorem filter2_32 : (fun s => paired s → tree4.has s (stamp s)=true) s2_32 := by decide +kernel
theorem filter2_33 : (fun s => paired s → tree4.has s (stamp s)=true) s2_33 := by decide +kernel
theorem filter2_34 : (fun s => paired s → tree4.has s (stamp s)=true) s2_34 := by decide +kernel
theorem filter2_35 : (fun s => paired s → tree4.has s (stamp s)=true) s2_35 := by decide +kernel
theorem filter2_36 : (fun s => paired s → tree4.has s (stamp s)=true) s2_36 := by decide +kernel
theorem filter2_37 : (fun s => paired s → tree4.has s (stamp s)=true) s2_37 := by decide +kernel
theorem filter2_38 : (fun s => paired s → tree4.has s (stamp s)=true) s2_38 := by decide +kernel
theorem filter2_39 : (fun s => paired s → tree4.has s (stamp s)=true) s2_39 := by decide +kernel
theorem filter2_40 : (fun s => paired s → tree4.has s (stamp s)=true) s2_40 := by decide +kernel
theorem filter2_41 : (fun s => paired s → tree4.has s (stamp s)=true) s2_41 := by decide +kernel
theorem filter2_42 : (fun s => paired s → tree4.has s (stamp s)=true) s2_42 := by decide +kernel
theorem filter2_43 : (fun s => paired s → tree4.has s (stamp s)=true) s2_43 := by decide +kernel
theorem filter2_44 : (fun s => paired s → tree4.has s (stamp s)=true) s2_44 := by decide +kernel
theorem filter2_45 : (fun s => paired s → tree4.has s (stamp s)=true) s2_45 := by decide +kernel
theorem filterTree2_0 : ∀ s ∈ t2_0.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_0 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_1 : ∀ s ∈ t2_1.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_1 filterTree2_0 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_3 : ∀ s ∈ t2_3.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_3 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_4 : ∀ s ∈ t2_4.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_4 filterTree2_3 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_2 : ∀ s ∈ t2_2.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_2 filterTree2_1 filterTree2_4
theorem filterTree2_6 : ∀ s ∈ t2_6.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_6 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_7 : ∀ s ∈ t2_7.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_7 filterTree2_6 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_9 : ∀ s ∈ t2_9.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_9 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_10 : ∀ s ∈ t2_10.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_10 filterTree2_9 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_8 : ∀ s ∈ t2_8.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_8 filterTree2_7 filterTree2_10
theorem filterTree2_5 : ∀ s ∈ t2_5.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_5 filterTree2_2 filterTree2_8
theorem filterTree2_12 : ∀ s ∈ t2_12.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_12 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_13 : ∀ s ∈ t2_13.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_13 filterTree2_12 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_15 : ∀ s ∈ t2_15.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_15 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_16 : ∀ s ∈ t2_16.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_16 filterTree2_15 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_14 : ∀ s ∈ t2_14.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_14 filterTree2_13 filterTree2_16
theorem filterTree2_18 : ∀ s ∈ t2_18.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_18 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_19 : ∀ s ∈ t2_19.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_19 filterTree2_18 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_21 : ∀ s ∈ t2_21.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_21 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_22 : ∀ s ∈ t2_22.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_22 filterTree2_21 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_20 : ∀ s ∈ t2_20.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_20 filterTree2_19 filterTree2_22
theorem filterTree2_17 : ∀ s ∈ t2_17.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_17 filterTree2_14 filterTree2_20
theorem filterTree2_11 : ∀ s ∈ t2_11.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_11 filterTree2_5 filterTree2_17
theorem filterTree2_24 : ∀ s ∈ t2_24.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_24 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_25 : ∀ s ∈ t2_25.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_25 filterTree2_24 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_27 : ∀ s ∈ t2_27.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_27 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_28 : ∀ s ∈ t2_28.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_28 filterTree2_27 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_26 : ∀ s ∈ t2_26.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_26 filterTree2_25 filterTree2_28
theorem filterTree2_30 : ∀ s ∈ t2_30.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_30 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_31 : ∀ s ∈ t2_31.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_31 filterTree2_30 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_33 : ∀ s ∈ t2_33.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_33 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_34 : ∀ s ∈ t2_34.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_34 filterTree2_33 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_32 : ∀ s ∈ t2_32.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_32 filterTree2_31 filterTree2_34
theorem filterTree2_29 : ∀ s ∈ t2_29.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_29 filterTree2_26 filterTree2_32
theorem filterTree2_36 : ∀ s ∈ t2_36.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_36 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_37 : ∀ s ∈ t2_37.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_37 filterTree2_36 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_39 : ∀ s ∈ t2_39.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_39 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_40 : ∀ s ∈ t2_40.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_40 filterTree2_39 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_38 : ∀ s ∈ t2_38.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_38 filterTree2_37 filterTree2_40
theorem filterTree2_42 : ∀ s ∈ t2_42.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_42 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_43 : ∀ s ∈ t2_43.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_43 filterTree2_42 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_45 : ∀ s ∈ t2_45.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_45 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree2_44 : ∀ s ∈ t2_44.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_44 filterTree2_43 filterTree2_45
theorem filterTree2_41 : ∀ s ∈ t2_41.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_41 filterTree2_38 filterTree2_44
theorem filterTree2_35 : ∀ s ∈ t2_35.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_35 filterTree2_29 filterTree2_41
theorem filterTree2_23 : ∀ s ∈ t2_23.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter2_23 filterTree2_11 filterTree2_35
theorem pass2 : ∀ s∈tree2.items, paired s → tree4.has s (stamp s)=true := filterTree2_23
theorem test3_0 : goodNext tree4 true s3_0 := by decide +kernel
theorem test3_1 : goodNext tree4 true s3_1 := by decide +kernel
theorem test3_2 : goodNext tree4 true s3_2 := by decide +kernel
theorem test3_3 : goodNext tree4 true s3_3 := by decide +kernel
theorem test3_4 : goodNext tree4 true s3_4 := by decide +kernel
theorem test3_5 : goodNext tree4 true s3_5 := by decide +kernel
theorem test3_6 : goodNext tree4 true s3_6 := by decide +kernel
theorem test3_7 : goodNext tree4 true s3_7 := by decide +kernel
theorem test3_8 : goodNext tree4 true s3_8 := by decide +kernel
theorem test3_9 : goodNext tree4 true s3_9 := by decide +kernel
theorem test3_10 : goodNext tree4 true s3_10 := by decide +kernel
theorem test3_11 : goodNext tree4 true s3_11 := by decide +kernel
theorem test3_12 : goodNext tree4 true s3_12 := by decide +kernel
theorem test3_13 : goodNext tree4 true s3_13 := by decide +kernel
theorem test3_14 : goodNext tree4 true s3_14 := by decide +kernel
theorem test3_15 : goodNext tree4 true s3_15 := by decide +kernel
theorem test3_16 : goodNext tree4 true s3_16 := by decide +kernel
theorem test3_17 : goodNext tree4 true s3_17 := by decide +kernel
theorem test3_18 : goodNext tree4 true s3_18 := by decide +kernel
theorem test3_19 : goodNext tree4 true s3_19 := by decide +kernel
theorem test3_20 : goodNext tree4 true s3_20 := by decide +kernel
theorem test3_21 : goodNext tree4 true s3_21 := by decide +kernel
theorem test3_22 : goodNext tree4 true s3_22 := by decide +kernel
theorem test3_23 : goodNext tree4 true s3_23 := by decide +kernel
theorem test3_24 : goodNext tree4 true s3_24 := by decide +kernel
theorem test3_25 : goodNext tree4 true s3_25 := by decide +kernel
theorem test3_26 : goodNext tree4 true s3_26 := by decide +kernel
theorem test3_27 : goodNext tree4 true s3_27 := by decide +kernel
theorem test3_28 : goodNext tree4 true s3_28 := by decide +kernel
theorem test3_29 : goodNext tree4 true s3_29 := by decide +kernel
theorem test3_30 : goodNext tree4 true s3_30 := by decide +kernel
theorem test3_31 : goodNext tree4 true s3_31 := by decide +kernel
theorem test3_32 : goodNext tree4 true s3_32 := by decide +kernel
theorem test3_33 : goodNext tree4 true s3_33 := by decide +kernel
theorem test3_34 : goodNext tree4 true s3_34 := by decide +kernel
theorem test3_35 : goodNext tree4 true s3_35 := by decide +kernel
theorem test3_36 : goodNext tree4 true s3_36 := by decide +kernel
theorem test3_37 : goodNext tree4 true s3_37 := by decide +kernel
theorem test3_38 : goodNext tree4 true s3_38 := by decide +kernel
theorem test3_39 : goodNext tree4 true s3_39 := by decide +kernel
theorem test3_40 : goodNext tree4 true s3_40 := by decide +kernel
theorem test3_41 : goodNext tree4 true s3_41 := by decide +kernel
theorem test3_42 : goodNext tree4 true s3_42 := by decide +kernel
theorem test3_43 : goodNext tree4 true s3_43 := by decide +kernel
theorem test3_44 : goodNext tree4 true s3_44 := by decide +kernel
theorem test3_45 : goodNext tree4 true s3_45 := by decide +kernel
theorem test3_46 : goodNext tree4 true s3_46 := by decide +kernel
theorem test3_47 : goodNext tree4 true s3_47 := by decide +kernel
theorem test3_48 : goodNext tree4 true s3_48 := by decide +kernel
theorem test3_49 : goodNext tree4 true s3_49 := by decide +kernel
theorem test3_50 : goodNext tree4 true s3_50 := by decide +kernel
theorem test3_51 : goodNext tree4 true s3_51 := by decide +kernel
theorem test3_52 : goodNext tree4 true s3_52 := by decide +kernel
theorem test3_53 : goodNext tree4 true s3_53 := by decide +kernel
theorem test3_54 : goodNext tree4 true s3_54 := by decide +kernel
theorem test3_55 : goodNext tree4 true s3_55 := by decide +kernel
theorem test3_56 : goodNext tree4 true s3_56 := by decide +kernel
theorem test3_57 : goodNext tree4 true s3_57 := by decide +kernel
theorem test3_58 : goodNext tree4 true s3_58 := by decide +kernel
theorem test3_59 : goodNext tree4 true s3_59 := by decide +kernel
theorem test3_60 : goodNext tree4 true s3_60 := by decide +kernel
theorem test3_61 : goodNext tree4 true s3_61 := by decide +kernel
theorem test3_62 : goodNext tree4 true s3_62 := by decide +kernel
theorem test3_63 : goodNext tree4 true s3_63 := by decide +kernel
theorem test3_64 : goodNext tree4 true s3_64 := by decide +kernel
theorem test3_65 : goodNext tree4 true s3_65 := by decide +kernel
theorem test3_66 : goodNext tree4 true s3_66 := by decide +kernel
theorem test3_67 : goodNext tree4 true s3_67 := by decide +kernel
theorem test3_68 : goodNext tree4 true s3_68 := by decide +kernel
theorem test3_69 : goodNext tree4 true s3_69 := by decide +kernel
theorem test3_70 : goodNext tree4 true s3_70 := by decide +kernel
theorem test3_71 : goodNext tree4 true s3_71 := by decide +kernel
theorem test3_72 : goodNext tree4 true s3_72 := by decide +kernel
theorem test3_73 : goodNext tree4 true s3_73 := by decide +kernel
theorem test3_74 : goodNext tree4 true s3_74 := by decide +kernel
theorem test3_75 : goodNext tree4 true s3_75 := by decide +kernel
theorem test3_76 : goodNext tree4 true s3_76 := by decide +kernel
theorem test3_77 : goodNext tree4 true s3_77 := by decide +kernel
theorem test3_78 : goodNext tree4 true s3_78 := by decide +kernel
theorem test3_79 : goodNext tree4 true s3_79 := by decide +kernel
theorem test3_80 : goodNext tree4 true s3_80 := by decide +kernel
theorem test3_81 : goodNext tree4 true s3_81 := by decide +kernel
theorem test3_82 : goodNext tree4 true s3_82 := by decide +kernel
theorem test3_83 : goodNext tree4 true s3_83 := by decide +kernel
theorem test3_84 : goodNext tree4 true s3_84 := by decide +kernel
theorem test3_85 : goodNext tree4 true s3_85 := by decide +kernel
theorem test3_86 : goodNext tree4 true s3_86 := by decide +kernel
theorem test3_87 : goodNext tree4 true s3_87 := by decide +kernel
theorem test3_88 : goodNext tree4 true s3_88 := by decide +kernel
theorem test3_89 : goodNext tree4 true s3_89 := by decide +kernel
theorem test3_90 : goodNext tree4 true s3_90 := by decide +kernel
theorem test3_91 : goodNext tree4 true s3_91 := by decide +kernel
theorem test3_92 : goodNext tree4 true s3_92 := by decide +kernel
theorem test3_93 : goodNext tree4 true s3_93 := by decide +kernel
theorem test3_94 : goodNext tree4 true s3_94 := by decide +kernel
theorem test3_95 : goodNext tree4 true s3_95 := by decide +kernel
theorem test3_96 : goodNext tree4 true s3_96 := by decide +kernel
theorem test3_97 : goodNext tree4 true s3_97 := by decide +kernel
theorem test3_98 : goodNext tree4 true s3_98 := by decide +kernel
theorem test3_99 : goodNext tree4 true s3_99 := by decide +kernel
theorem test3_100 : goodNext tree4 true s3_100 := by decide +kernel
theorem test3_101 : goodNext tree4 true s3_101 := by decide +kernel
theorem test3_102 : goodNext tree4 true s3_102 := by decide +kernel
theorem test3_103 : goodNext tree4 true s3_103 := by decide +kernel
theorem test3_104 : goodNext tree4 true s3_104 := by decide +kernel
theorem test3_105 : goodNext tree4 true s3_105 := by decide +kernel
theorem test3_106 : goodNext tree4 true s3_106 := by decide +kernel
theorem test3_107 : goodNext tree4 true s3_107 := by decide +kernel
theorem test3_108 : goodNext tree4 true s3_108 := by decide +kernel
theorem test3_109 : goodNext tree4 true s3_109 := by decide +kernel
theorem test3_110 : goodNext tree4 true s3_110 := by decide +kernel
theorem test3_111 : goodNext tree4 true s3_111 := by decide +kernel
theorem test3_112 : goodNext tree4 true s3_112 := by decide +kernel
theorem test3_113 : goodNext tree4 true s3_113 := by decide +kernel
theorem test3_114 : goodNext tree4 true s3_114 := by decide +kernel
theorem test3_115 : goodNext tree4 true s3_115 := by decide +kernel
theorem test3_116 : goodNext tree4 true s3_116 := by decide +kernel
theorem test3_117 : goodNext tree4 true s3_117 := by decide +kernel
theorem test3_118 : goodNext tree4 true s3_118 := by decide +kernel
theorem test3_119 : goodNext tree4 true s3_119 := by decide +kernel
theorem test3_120 : goodNext tree4 true s3_120 := by decide +kernel
theorem test3_121 : goodNext tree4 true s3_121 := by decide +kernel
theorem test3_122 : goodNext tree4 true s3_122 := by decide +kernel
theorem test3_123 : goodNext tree4 true s3_123 := by decide +kernel
theorem test3_124 : goodNext tree4 true s3_124 := by decide +kernel
theorem test3_125 : goodNext tree4 true s3_125 := by decide +kernel
theorem test3_126 : goodNext tree4 true s3_126 := by decide +kernel
theorem test3_127 : goodNext tree4 true s3_127 := by decide +kernel
theorem test3_128 : goodNext tree4 true s3_128 := by decide +kernel
theorem test3_129 : goodNext tree4 true s3_129 := by decide +kernel
theorem test3_130 : goodNext tree4 true s3_130 := by decide +kernel
theorem test3_131 : goodNext tree4 true s3_131 := by decide +kernel
theorem test3_132 : goodNext tree4 true s3_132 := by decide +kernel
theorem test3_133 : goodNext tree4 true s3_133 := by decide +kernel
theorem test3_134 : goodNext tree4 true s3_134 := by decide +kernel
theorem test3_135 : goodNext tree4 true s3_135 := by decide +kernel
theorem test3_136 : goodNext tree4 true s3_136 := by decide +kernel
theorem test3_137 : goodNext tree4 true s3_137 := by decide +kernel
theorem test3_138 : goodNext tree4 true s3_138 := by decide +kernel
theorem test3_139 : goodNext tree4 true s3_139 := by decide +kernel
theorem test3_140 : goodNext tree4 true s3_140 := by decide +kernel
theorem test3_141 : goodNext tree4 true s3_141 := by decide +kernel
theorem test3_142 : goodNext tree4 true s3_142 := by decide +kernel
theorem test3_143 : goodNext tree4 true s3_143 := by decide +kernel
theorem test3_144 : goodNext tree4 true s3_144 := by decide +kernel
theorem test3_145 : goodNext tree4 true s3_145 := by decide +kernel
theorem test3_146 : goodNext tree4 true s3_146 := by decide +kernel
theorem test3_147 : goodNext tree4 true s3_147 := by decide +kernel
theorem test3_148 : goodNext tree4 true s3_148 := by decide +kernel
theorem test3_149 : goodNext tree4 true s3_149 := by decide +kernel
theorem test3_150 : goodNext tree4 true s3_150 := by decide +kernel
theorem test3_151 : goodNext tree4 true s3_151 := by decide +kernel
theorem test3_152 : goodNext tree4 true s3_152 := by decide +kernel
theorem test3_153 : goodNext tree4 true s3_153 := by decide +kernel
theorem test3_154 : goodNext tree4 true s3_154 := by decide +kernel
theorem test3_155 : goodNext tree4 true s3_155 := by decide +kernel
theorem test3_156 : goodNext tree4 true s3_156 := by decide +kernel
theorem test3_157 : goodNext tree4 true s3_157 := by decide +kernel
theorem test3_158 : goodNext tree4 true s3_158 := by decide +kernel
theorem test3_159 : goodNext tree4 true s3_159 := by decide +kernel
theorem test3_160 : goodNext tree4 true s3_160 := by decide +kernel
theorem test3_161 : goodNext tree4 true s3_161 := by decide +kernel
theorem test3_162 : goodNext tree4 true s3_162 := by decide +kernel
theorem test3_163 : goodNext tree4 true s3_163 := by decide +kernel
theorem test3_164 : goodNext tree4 true s3_164 := by decide +kernel
theorem test3_165 : goodNext tree4 true s3_165 := by decide +kernel
theorem test3_166 : goodNext tree4 true s3_166 := by decide +kernel
theorem test3_167 : goodNext tree4 true s3_167 := by decide +kernel
theorem test3_168 : goodNext tree4 true s3_168 := by decide +kernel
theorem test3_169 : goodNext tree4 true s3_169 := by decide +kernel
theorem test3_170 : goodNext tree4 true s3_170 := by decide +kernel
theorem test3_171 : goodNext tree4 true s3_171 := by decide +kernel
theorem test3_172 : goodNext tree4 true s3_172 := by decide +kernel
theorem test3_173 : goodNext tree4 true s3_173 := by decide +kernel
theorem test3_174 : goodNext tree4 true s3_174 := by decide +kernel
theorem test3_175 : goodNext tree4 true s3_175 := by decide +kernel
theorem test3_176 : goodNext tree4 true s3_176 := by decide +kernel
theorem test3_177 : goodNext tree4 true s3_177 := by decide +kernel
theorem test3_178 : goodNext tree4 true s3_178 := by decide +kernel
theorem test3_179 : goodNext tree4 true s3_179 := by decide +kernel
theorem test3_180 : goodNext tree4 true s3_180 := by decide +kernel
theorem test3_181 : goodNext tree4 true s3_181 := by decide +kernel
theorem test3_182 : goodNext tree4 true s3_182 := by decide +kernel
theorem test3_183 : goodNext tree4 true s3_183 := by decide +kernel
theorem test3_184 : goodNext tree4 true s3_184 := by decide +kernel
theorem test3_185 : goodNext tree4 true s3_185 := by decide +kernel
theorem test3_186 : goodNext tree4 true s3_186 := by decide +kernel
theorem test3_187 : goodNext tree4 true s3_187 := by decide +kernel
theorem test3_188 : goodNext tree4 true s3_188 := by decide +kernel
theorem test3_189 : goodNext tree4 true s3_189 := by decide +kernel
theorem test3_190 : goodNext tree4 true s3_190 := by decide +kernel
theorem test3_191 : goodNext tree4 true s3_191 := by decide +kernel
theorem test3_192 : goodNext tree4 true s3_192 := by decide +kernel
theorem test3_193 : goodNext tree4 true s3_193 := by decide +kernel
theorem test3_194 : goodNext tree4 true s3_194 := by decide +kernel
theorem test3_195 : goodNext tree4 true s3_195 := by decide +kernel
theorem test3_196 : goodNext tree4 true s3_196 := by decide +kernel
theorem test3_197 : goodNext tree4 true s3_197 := by decide +kernel
theorem test3_198 : goodNext tree4 true s3_198 := by decide +kernel
theorem test3_199 : goodNext tree4 true s3_199 := by decide +kernel
theorem test3_200 : goodNext tree4 true s3_200 := by decide +kernel
theorem test3_201 : goodNext tree4 true s3_201 := by decide +kernel
theorem test3_202 : goodNext tree4 true s3_202 := by decide +kernel
theorem test3_203 : goodNext tree4 true s3_203 := by decide +kernel
theorem test3_204 : goodNext tree4 true s3_204 := by decide +kernel
theorem test3_205 : goodNext tree4 true s3_205 := by decide +kernel
theorem test3_206 : goodNext tree4 true s3_206 := by decide +kernel
theorem test3_207 : goodNext tree4 true s3_207 := by decide +kernel
theorem test3_208 : goodNext tree4 true s3_208 := by decide +kernel
theorem test3_209 : goodNext tree4 true s3_209 := by decide +kernel
theorem test3_210 : goodNext tree4 true s3_210 := by decide +kernel
theorem test3_211 : goodNext tree4 true s3_211 := by decide +kernel
theorem test3_212 : goodNext tree4 true s3_212 := by decide +kernel
theorem test3_213 : goodNext tree4 true s3_213 := by decide +kernel
theorem test3_214 : goodNext tree4 true s3_214 := by decide +kernel
theorem test3_215 : goodNext tree4 true s3_215 := by decide +kernel
theorem test3_216 : goodNext tree4 true s3_216 := by decide +kernel
theorem test3_217 : goodNext tree4 true s3_217 := by decide +kernel
theorem test3_218 : goodNext tree4 true s3_218 := by decide +kernel
theorem test3_219 : goodNext tree4 true s3_219 := by decide +kernel
theorem test3_220 : goodNext tree4 true s3_220 := by decide +kernel
theorem test3_221 : goodNext tree4 true s3_221 := by decide +kernel
theorem test3_222 : goodNext tree4 true s3_222 := by decide +kernel
theorem test3_223 : goodNext tree4 true s3_223 := by decide +kernel
theorem test3_224 : goodNext tree4 true s3_224 := by decide +kernel
theorem test3_225 : goodNext tree4 true s3_225 := by decide +kernel
theorem test3_226 : goodNext tree4 true s3_226 := by decide +kernel
theorem test3_227 : goodNext tree4 true s3_227 := by decide +kernel
theorem test3_228 : goodNext tree4 true s3_228 := by decide +kernel
theorem test3_229 : goodNext tree4 true s3_229 := by decide +kernel
theorem test3_230 : goodNext tree4 true s3_230 := by decide +kernel
theorem test3_231 : goodNext tree4 true s3_231 := by decide +kernel
theorem test3_232 : goodNext tree4 true s3_232 := by decide +kernel
theorem test3_233 : goodNext tree4 true s3_233 := by decide +kernel
theorem test3_234 : goodNext tree4 true s3_234 := by decide +kernel
theorem test3_235 : goodNext tree4 true s3_235 := by decide +kernel
theorem test3_236 : goodNext tree4 true s3_236 := by decide +kernel
theorem test3_237 : goodNext tree4 true s3_237 := by decide +kernel
theorem test3_238 : goodNext tree4 true s3_238 := by decide +kernel
theorem test3_239 : goodNext tree4 true s3_239 := by decide +kernel
theorem test3_240 : goodNext tree4 true s3_240 := by decide +kernel
theorem test3_241 : goodNext tree4 true s3_241 := by decide +kernel
theorem test3_242 : goodNext tree4 true s3_242 := by decide +kernel
theorem test3_243 : goodNext tree4 true s3_243 := by decide +kernel
theorem test3_244 : goodNext tree4 true s3_244 := by decide +kernel
theorem test3_245 : goodNext tree4 true s3_245 := by decide +kernel
theorem test3_246 : goodNext tree4 true s3_246 := by decide +kernel
theorem test3_247 : goodNext tree4 true s3_247 := by decide +kernel
theorem test3_248 : goodNext tree4 true s3_248 := by decide +kernel
theorem test3_249 : goodNext tree4 true s3_249 := by decide +kernel
theorem test3_250 : goodNext tree4 true s3_250 := by decide +kernel
theorem test3_251 : goodNext tree4 true s3_251 := by decide +kernel
theorem test3_252 : goodNext tree4 true s3_252 := by decide +kernel
theorem test3_253 : goodNext tree4 true s3_253 := by decide +kernel
theorem test3_254 : goodNext tree4 true s3_254 := by decide +kernel
theorem test3_255 : goodNext tree4 true s3_255 := by decide +kernel
theorem test3_256 : goodNext tree4 true s3_256 := by decide +kernel
theorem test3_257 : goodNext tree4 true s3_257 := by decide +kernel
theorem test3_258 : goodNext tree4 true s3_258 := by decide +kernel
theorem test3_259 : goodNext tree4 true s3_259 := by decide +kernel
theorem test3_260 : goodNext tree4 true s3_260 := by decide +kernel
theorem test3_261 : goodNext tree4 true s3_261 := by decide +kernel
theorem test3_262 : goodNext tree4 true s3_262 := by decide +kernel
theorem test3_263 : goodNext tree4 true s3_263 := by decide +kernel
theorem test3_264 : goodNext tree4 true s3_264 := by decide +kernel
theorem test3_265 : goodNext tree4 true s3_265 := by decide +kernel
theorem test3_266 : goodNext tree4 true s3_266 := by decide +kernel
theorem test3_267 : goodNext tree4 true s3_267 := by decide +kernel
theorem test3_268 : goodNext tree4 true s3_268 := by decide +kernel
theorem test3_269 : goodNext tree4 true s3_269 := by decide +kernel
theorem test3_270 : goodNext tree4 true s3_270 := by decide +kernel
theorem test3_271 : goodNext tree4 true s3_271 := by decide +kernel
theorem test3_272 : goodNext tree4 true s3_272 := by decide +kernel
theorem test3_273 : goodNext tree4 true s3_273 := by decide +kernel
theorem test3_274 : goodNext tree4 true s3_274 := by decide +kernel
theorem test3_275 : goodNext tree4 true s3_275 := by decide +kernel
theorem test3_276 : goodNext tree4 true s3_276 := by decide +kernel
theorem test3_277 : goodNext tree4 true s3_277 := by decide +kernel
theorem test3_278 : goodNext tree4 true s3_278 := by decide +kernel
theorem test3_279 : goodNext tree4 true s3_279 := by decide +kernel
theorem test3_280 : goodNext tree4 true s3_280 := by decide +kernel
theorem test3_281 : goodNext tree4 true s3_281 := by decide +kernel
theorem test3_282 : goodNext tree4 true s3_282 := by decide +kernel
theorem test3_283 : goodNext tree4 true s3_283 := by decide +kernel
theorem test3_284 : goodNext tree4 true s3_284 := by decide +kernel
theorem test3_285 : goodNext tree4 true s3_285 := by decide +kernel
theorem test3_286 : goodNext tree4 true s3_286 := by decide +kernel
theorem test3_287 : goodNext tree4 true s3_287 := by decide +kernel
theorem test3_288 : goodNext tree4 true s3_288 := by decide +kernel
theorem test3_289 : goodNext tree4 true s3_289 := by decide +kernel
theorem test3_290 : goodNext tree4 true s3_290 := by decide +kernel
theorem test3_291 : goodNext tree4 true s3_291 := by decide +kernel
theorem test3_292 : goodNext tree4 true s3_292 := by decide +kernel
theorem test3_293 : goodNext tree4 true s3_293 := by decide +kernel
theorem test3_294 : goodNext tree4 true s3_294 := by decide +kernel
theorem test3_295 : goodNext tree4 true s3_295 := by decide +kernel
theorem test3_296 : goodNext tree4 true s3_296 := by decide +kernel
theorem test3_297 : goodNext tree4 true s3_297 := by decide +kernel
theorem test3_298 : goodNext tree4 true s3_298 := by decide +kernel
theorem test3_299 : goodNext tree4 true s3_299 := by decide +kernel
theorem test3_300 : goodNext tree4 true s3_300 := by decide +kernel
theorem test3_301 : goodNext tree4 true s3_301 := by decide +kernel
theorem test3_302 : goodNext tree4 true s3_302 := by decide +kernel
theorem test3_303 : goodNext tree4 true s3_303 := by decide +kernel
theorem test3_304 : goodNext tree4 true s3_304 := by decide +kernel
theorem test3_305 : goodNext tree4 true s3_305 := by decide +kernel
theorem test3_306 : goodNext tree4 true s3_306 := by decide +kernel
theorem test3_307 : goodNext tree4 true s3_307 := by decide +kernel
theorem test3_308 : goodNext tree4 true s3_308 := by decide +kernel
theorem test3_309 : goodNext tree4 true s3_309 := by decide +kernel
theorem test3_310 : goodNext tree4 true s3_310 := by decide +kernel
theorem test3_311 : goodNext tree4 true s3_311 := by decide +kernel
theorem test3_312 : goodNext tree4 true s3_312 := by decide +kernel
theorem test3_313 : goodNext tree4 true s3_313 := by decide +kernel
theorem test3_314 : goodNext tree4 true s3_314 := by decide +kernel
theorem test3_315 : goodNext tree4 true s3_315 := by decide +kernel
theorem test3_316 : goodNext tree4 true s3_316 := by decide +kernel
theorem test3_317 : goodNext tree4 true s3_317 := by decide +kernel
theorem test3_318 : goodNext tree4 true s3_318 := by decide +kernel
theorem test3_319 : goodNext tree4 true s3_319 := by decide +kernel
theorem test3_320 : goodNext tree4 true s3_320 := by decide +kernel
theorem test3_321 : goodNext tree4 true s3_321 := by decide +kernel
theorem test3_322 : goodNext tree4 true s3_322 := by decide +kernel
theorem test3_323 : goodNext tree4 true s3_323 := by decide +kernel
theorem test3_324 : goodNext tree4 true s3_324 := by decide +kernel
theorem test3_325 : goodNext tree4 true s3_325 := by decide +kernel
theorem test3_326 : goodNext tree4 true s3_326 := by decide +kernel
theorem test3_327 : goodNext tree4 true s3_327 := by decide +kernel
theorem test3_328 : goodNext tree4 true s3_328 := by decide +kernel
theorem test3_329 : goodNext tree4 true s3_329 := by decide +kernel
theorem test3_330 : goodNext tree4 true s3_330 := by decide +kernel
theorem test3_331 : goodNext tree4 true s3_331 := by decide +kernel
theorem test3_332 : goodNext tree4 true s3_332 := by decide +kernel
theorem test3_333 : goodNext tree4 true s3_333 := by decide +kernel
theorem test3_334 : goodNext tree4 true s3_334 := by decide +kernel
theorem test3_335 : goodNext tree4 true s3_335 := by decide +kernel
theorem test3_336 : goodNext tree4 true s3_336 := by decide +kernel
theorem test3_337 : goodNext tree4 true s3_337 := by decide +kernel
theorem test3_338 : goodNext tree4 true s3_338 := by decide +kernel
theorem test3_339 : goodNext tree4 true s3_339 := by decide +kernel
theorem test3_340 : goodNext tree4 true s3_340 := by decide +kernel
theorem test3_341 : goodNext tree4 true s3_341 := by decide +kernel
theorem test3_342 : goodNext tree4 true s3_342 := by decide +kernel
theorem test3_343 : goodNext tree4 true s3_343 := by decide +kernel
theorem test3_344 : goodNext tree4 true s3_344 := by decide +kernel
theorem test3_345 : goodNext tree4 true s3_345 := by decide +kernel
theorem test3_346 : goodNext tree4 true s3_346 := by decide +kernel
theorem test3_347 : goodNext tree4 true s3_347 := by decide +kernel
theorem test3_348 : goodNext tree4 true s3_348 := by decide +kernel
theorem test3_349 : goodNext tree4 true s3_349 := by decide +kernel
theorem test3_350 : goodNext tree4 true s3_350 := by decide +kernel
theorem test3_351 : goodNext tree4 true s3_351 := by decide +kernel
theorem test3_352 : goodNext tree4 true s3_352 := by decide +kernel
theorem test3_353 : goodNext tree4 true s3_353 := by decide +kernel
theorem test3_354 : goodNext tree4 true s3_354 := by decide +kernel
theorem test3_355 : goodNext tree4 true s3_355 := by decide +kernel
theorem test3_356 : goodNext tree4 true s3_356 := by decide +kernel
theorem test3_357 : goodNext tree4 true s3_357 := by decide +kernel
theorem test3_358 : goodNext tree4 true s3_358 := by decide +kernel
theorem test3_359 : goodNext tree4 true s3_359 := by decide +kernel
theorem test3_360 : goodNext tree4 true s3_360 := by decide +kernel
theorem test3_361 : goodNext tree4 true s3_361 := by decide +kernel
theorem test3_362 : goodNext tree4 true s3_362 := by decide +kernel
theorem test3_363 : goodNext tree4 true s3_363 := by decide +kernel
theorem test3_364 : goodNext tree4 true s3_364 := by decide +kernel
theorem test3_365 : goodNext tree4 true s3_365 := by decide +kernel
theorem test3_366 : goodNext tree4 true s3_366 := by decide +kernel
theorem test3_367 : goodNext tree4 true s3_367 := by decide +kernel
theorem test3_368 : goodNext tree4 true s3_368 := by decide +kernel
theorem test3_369 : goodNext tree4 true s3_369 := by decide +kernel
theorem test3_370 : goodNext tree4 true s3_370 := by decide +kernel
theorem test3_371 : goodNext tree4 true s3_371 := by decide +kernel
theorem test3_372 : goodNext tree4 true s3_372 := by decide +kernel
theorem test3_373 : goodNext tree4 true s3_373 := by decide +kernel
theorem test3_374 : goodNext tree4 true s3_374 := by decide +kernel
theorem test3_375 : goodNext tree4 true s3_375 := by decide +kernel
theorem test3_376 : goodNext tree4 true s3_376 := by decide +kernel
theorem test3_377 : goodNext tree4 true s3_377 := by decide +kernel
theorem test3_378 : goodNext tree4 true s3_378 := by decide +kernel
theorem test3_379 : goodNext tree4 true s3_379 := by decide +kernel
theorem test3_380 : goodNext tree4 true s3_380 := by decide +kernel
theorem test3_381 : goodNext tree4 true s3_381 := by decide +kernel
theorem test3_382 : goodNext tree4 true s3_382 := by decide +kernel
theorem test3_383 : goodNext tree4 true s3_383 := by decide +kernel
theorem test3_384 : goodNext tree4 true s3_384 := by decide +kernel
theorem test3_385 : goodNext tree4 true s3_385 := by decide +kernel
theorem test3_386 : goodNext tree4 true s3_386 := by decide +kernel
theorem test3_387 : goodNext tree4 true s3_387 := by decide +kernel
theorem test3_388 : goodNext tree4 true s3_388 := by decide +kernel
theorem test3_389 : goodNext tree4 true s3_389 := by decide +kernel
theorem test3_390 : goodNext tree4 true s3_390 := by decide +kernel
theorem nextTree3_0 : ∀ s ∈ t3_0.items, (goodNext tree4 true) s := allNode _ test3_0 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_2 : ∀ s ∈ t3_2.items, (goodNext tree4 true) s := allNode _ test3_2 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_1 : ∀ s ∈ t3_1.items, (goodNext tree4 true) s := allNode _ test3_1 nextTree3_0 nextTree3_2
theorem nextTree3_4 : ∀ s ∈ t3_4.items, (goodNext tree4 true) s := allNode _ test3_4 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_5 : ∀ s ∈ t3_5.items, (goodNext tree4 true) s := allNode _ test3_5 nextTree3_4 (allEmpty (goodNext tree4 true))
theorem nextTree3_3 : ∀ s ∈ t3_3.items, (goodNext tree4 true) s := allNode _ test3_3 nextTree3_1 nextTree3_5
theorem nextTree3_7 : ∀ s ∈ t3_7.items, (goodNext tree4 true) s := allNode _ test3_7 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_8 : ∀ s ∈ t3_8.items, (goodNext tree4 true) s := allNode _ test3_8 nextTree3_7 (allEmpty (goodNext tree4 true))
theorem nextTree3_10 : ∀ s ∈ t3_10.items, (goodNext tree4 true) s := allNode _ test3_10 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_11 : ∀ s ∈ t3_11.items, (goodNext tree4 true) s := allNode _ test3_11 nextTree3_10 (allEmpty (goodNext tree4 true))
theorem nextTree3_9 : ∀ s ∈ t3_9.items, (goodNext tree4 true) s := allNode _ test3_9 nextTree3_8 nextTree3_11
theorem nextTree3_6 : ∀ s ∈ t3_6.items, (goodNext tree4 true) s := allNode _ test3_6 nextTree3_3 nextTree3_9
theorem nextTree3_13 : ∀ s ∈ t3_13.items, (goodNext tree4 true) s := allNode _ test3_13 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_14 : ∀ s ∈ t3_14.items, (goodNext tree4 true) s := allNode _ test3_14 nextTree3_13 (allEmpty (goodNext tree4 true))
theorem nextTree3_16 : ∀ s ∈ t3_16.items, (goodNext tree4 true) s := allNode _ test3_16 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_17 : ∀ s ∈ t3_17.items, (goodNext tree4 true) s := allNode _ test3_17 nextTree3_16 (allEmpty (goodNext tree4 true))
theorem nextTree3_15 : ∀ s ∈ t3_15.items, (goodNext tree4 true) s := allNode _ test3_15 nextTree3_14 nextTree3_17
theorem nextTree3_19 : ∀ s ∈ t3_19.items, (goodNext tree4 true) s := allNode _ test3_19 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_20 : ∀ s ∈ t3_20.items, (goodNext tree4 true) s := allNode _ test3_20 nextTree3_19 (allEmpty (goodNext tree4 true))
theorem nextTree3_22 : ∀ s ∈ t3_22.items, (goodNext tree4 true) s := allNode _ test3_22 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_23 : ∀ s ∈ t3_23.items, (goodNext tree4 true) s := allNode _ test3_23 nextTree3_22 (allEmpty (goodNext tree4 true))
theorem nextTree3_21 : ∀ s ∈ t3_21.items, (goodNext tree4 true) s := allNode _ test3_21 nextTree3_20 nextTree3_23
theorem nextTree3_18 : ∀ s ∈ t3_18.items, (goodNext tree4 true) s := allNode _ test3_18 nextTree3_15 nextTree3_21
theorem nextTree3_12 : ∀ s ∈ t3_12.items, (goodNext tree4 true) s := allNode _ test3_12 nextTree3_6 nextTree3_18
theorem nextTree3_25 : ∀ s ∈ t3_25.items, (goodNext tree4 true) s := allNode _ test3_25 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_26 : ∀ s ∈ t3_26.items, (goodNext tree4 true) s := allNode _ test3_26 nextTree3_25 (allEmpty (goodNext tree4 true))
theorem nextTree3_28 : ∀ s ∈ t3_28.items, (goodNext tree4 true) s := allNode _ test3_28 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_29 : ∀ s ∈ t3_29.items, (goodNext tree4 true) s := allNode _ test3_29 nextTree3_28 (allEmpty (goodNext tree4 true))
theorem nextTree3_27 : ∀ s ∈ t3_27.items, (goodNext tree4 true) s := allNode _ test3_27 nextTree3_26 nextTree3_29
theorem nextTree3_31 : ∀ s ∈ t3_31.items, (goodNext tree4 true) s := allNode _ test3_31 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_32 : ∀ s ∈ t3_32.items, (goodNext tree4 true) s := allNode _ test3_32 nextTree3_31 (allEmpty (goodNext tree4 true))
theorem nextTree3_34 : ∀ s ∈ t3_34.items, (goodNext tree4 true) s := allNode _ test3_34 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_35 : ∀ s ∈ t3_35.items, (goodNext tree4 true) s := allNode _ test3_35 nextTree3_34 (allEmpty (goodNext tree4 true))
theorem nextTree3_33 : ∀ s ∈ t3_33.items, (goodNext tree4 true) s := allNode _ test3_33 nextTree3_32 nextTree3_35
theorem nextTree3_30 : ∀ s ∈ t3_30.items, (goodNext tree4 true) s := allNode _ test3_30 nextTree3_27 nextTree3_33
theorem nextTree3_37 : ∀ s ∈ t3_37.items, (goodNext tree4 true) s := allNode _ test3_37 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_38 : ∀ s ∈ t3_38.items, (goodNext tree4 true) s := allNode _ test3_38 nextTree3_37 (allEmpty (goodNext tree4 true))
theorem nextTree3_40 : ∀ s ∈ t3_40.items, (goodNext tree4 true) s := allNode _ test3_40 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_41 : ∀ s ∈ t3_41.items, (goodNext tree4 true) s := allNode _ test3_41 nextTree3_40 (allEmpty (goodNext tree4 true))
theorem nextTree3_39 : ∀ s ∈ t3_39.items, (goodNext tree4 true) s := allNode _ test3_39 nextTree3_38 nextTree3_41
theorem nextTree3_43 : ∀ s ∈ t3_43.items, (goodNext tree4 true) s := allNode _ test3_43 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_44 : ∀ s ∈ t3_44.items, (goodNext tree4 true) s := allNode _ test3_44 nextTree3_43 (allEmpty (goodNext tree4 true))
theorem nextTree3_46 : ∀ s ∈ t3_46.items, (goodNext tree4 true) s := allNode _ test3_46 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_47 : ∀ s ∈ t3_47.items, (goodNext tree4 true) s := allNode _ test3_47 nextTree3_46 (allEmpty (goodNext tree4 true))
theorem nextTree3_45 : ∀ s ∈ t3_45.items, (goodNext tree4 true) s := allNode _ test3_45 nextTree3_44 nextTree3_47
theorem nextTree3_42 : ∀ s ∈ t3_42.items, (goodNext tree4 true) s := allNode _ test3_42 nextTree3_39 nextTree3_45
theorem nextTree3_36 : ∀ s ∈ t3_36.items, (goodNext tree4 true) s := allNode _ test3_36 nextTree3_30 nextTree3_42
theorem nextTree3_24 : ∀ s ∈ t3_24.items, (goodNext tree4 true) s := allNode _ test3_24 nextTree3_12 nextTree3_36
theorem nextTree3_49 : ∀ s ∈ t3_49.items, (goodNext tree4 true) s := allNode _ test3_49 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_51 : ∀ s ∈ t3_51.items, (goodNext tree4 true) s := allNode _ test3_51 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_50 : ∀ s ∈ t3_50.items, (goodNext tree4 true) s := allNode _ test3_50 nextTree3_49 nextTree3_51
theorem nextTree3_53 : ∀ s ∈ t3_53.items, (goodNext tree4 true) s := allNode _ test3_53 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_54 : ∀ s ∈ t3_54.items, (goodNext tree4 true) s := allNode _ test3_54 nextTree3_53 (allEmpty (goodNext tree4 true))
theorem nextTree3_52 : ∀ s ∈ t3_52.items, (goodNext tree4 true) s := allNode _ test3_52 nextTree3_50 nextTree3_54
theorem nextTree3_56 : ∀ s ∈ t3_56.items, (goodNext tree4 true) s := allNode _ test3_56 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_57 : ∀ s ∈ t3_57.items, (goodNext tree4 true) s := allNode _ test3_57 nextTree3_56 (allEmpty (goodNext tree4 true))
theorem nextTree3_59 : ∀ s ∈ t3_59.items, (goodNext tree4 true) s := allNode _ test3_59 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_60 : ∀ s ∈ t3_60.items, (goodNext tree4 true) s := allNode _ test3_60 nextTree3_59 (allEmpty (goodNext tree4 true))
theorem nextTree3_58 : ∀ s ∈ t3_58.items, (goodNext tree4 true) s := allNode _ test3_58 nextTree3_57 nextTree3_60
theorem nextTree3_55 : ∀ s ∈ t3_55.items, (goodNext tree4 true) s := allNode _ test3_55 nextTree3_52 nextTree3_58
theorem nextTree3_62 : ∀ s ∈ t3_62.items, (goodNext tree4 true) s := allNode _ test3_62 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_63 : ∀ s ∈ t3_63.items, (goodNext tree4 true) s := allNode _ test3_63 nextTree3_62 (allEmpty (goodNext tree4 true))
theorem nextTree3_65 : ∀ s ∈ t3_65.items, (goodNext tree4 true) s := allNode _ test3_65 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_66 : ∀ s ∈ t3_66.items, (goodNext tree4 true) s := allNode _ test3_66 nextTree3_65 (allEmpty (goodNext tree4 true))
theorem nextTree3_64 : ∀ s ∈ t3_64.items, (goodNext tree4 true) s := allNode _ test3_64 nextTree3_63 nextTree3_66
theorem nextTree3_68 : ∀ s ∈ t3_68.items, (goodNext tree4 true) s := allNode _ test3_68 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_69 : ∀ s ∈ t3_69.items, (goodNext tree4 true) s := allNode _ test3_69 nextTree3_68 (allEmpty (goodNext tree4 true))
theorem nextTree3_71 : ∀ s ∈ t3_71.items, (goodNext tree4 true) s := allNode _ test3_71 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_72 : ∀ s ∈ t3_72.items, (goodNext tree4 true) s := allNode _ test3_72 nextTree3_71 (allEmpty (goodNext tree4 true))
theorem nextTree3_70 : ∀ s ∈ t3_70.items, (goodNext tree4 true) s := allNode _ test3_70 nextTree3_69 nextTree3_72
theorem nextTree3_67 : ∀ s ∈ t3_67.items, (goodNext tree4 true) s := allNode _ test3_67 nextTree3_64 nextTree3_70
theorem nextTree3_61 : ∀ s ∈ t3_61.items, (goodNext tree4 true) s := allNode _ test3_61 nextTree3_55 nextTree3_67
theorem nextTree3_74 : ∀ s ∈ t3_74.items, (goodNext tree4 true) s := allNode _ test3_74 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_75 : ∀ s ∈ t3_75.items, (goodNext tree4 true) s := allNode _ test3_75 nextTree3_74 (allEmpty (goodNext tree4 true))
theorem nextTree3_77 : ∀ s ∈ t3_77.items, (goodNext tree4 true) s := allNode _ test3_77 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_78 : ∀ s ∈ t3_78.items, (goodNext tree4 true) s := allNode _ test3_78 nextTree3_77 (allEmpty (goodNext tree4 true))
theorem nextTree3_76 : ∀ s ∈ t3_76.items, (goodNext tree4 true) s := allNode _ test3_76 nextTree3_75 nextTree3_78
theorem nextTree3_80 : ∀ s ∈ t3_80.items, (goodNext tree4 true) s := allNode _ test3_80 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_81 : ∀ s ∈ t3_81.items, (goodNext tree4 true) s := allNode _ test3_81 nextTree3_80 (allEmpty (goodNext tree4 true))
theorem nextTree3_83 : ∀ s ∈ t3_83.items, (goodNext tree4 true) s := allNode _ test3_83 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_84 : ∀ s ∈ t3_84.items, (goodNext tree4 true) s := allNode _ test3_84 nextTree3_83 (allEmpty (goodNext tree4 true))
theorem nextTree3_82 : ∀ s ∈ t3_82.items, (goodNext tree4 true) s := allNode _ test3_82 nextTree3_81 nextTree3_84
theorem nextTree3_79 : ∀ s ∈ t3_79.items, (goodNext tree4 true) s := allNode _ test3_79 nextTree3_76 nextTree3_82
theorem nextTree3_86 : ∀ s ∈ t3_86.items, (goodNext tree4 true) s := allNode _ test3_86 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_87 : ∀ s ∈ t3_87.items, (goodNext tree4 true) s := allNode _ test3_87 nextTree3_86 (allEmpty (goodNext tree4 true))
theorem nextTree3_89 : ∀ s ∈ t3_89.items, (goodNext tree4 true) s := allNode _ test3_89 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_90 : ∀ s ∈ t3_90.items, (goodNext tree4 true) s := allNode _ test3_90 nextTree3_89 (allEmpty (goodNext tree4 true))
theorem nextTree3_88 : ∀ s ∈ t3_88.items, (goodNext tree4 true) s := allNode _ test3_88 nextTree3_87 nextTree3_90
theorem nextTree3_92 : ∀ s ∈ t3_92.items, (goodNext tree4 true) s := allNode _ test3_92 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_93 : ∀ s ∈ t3_93.items, (goodNext tree4 true) s := allNode _ test3_93 nextTree3_92 (allEmpty (goodNext tree4 true))
theorem nextTree3_95 : ∀ s ∈ t3_95.items, (goodNext tree4 true) s := allNode _ test3_95 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_96 : ∀ s ∈ t3_96.items, (goodNext tree4 true) s := allNode _ test3_96 nextTree3_95 (allEmpty (goodNext tree4 true))
theorem nextTree3_94 : ∀ s ∈ t3_94.items, (goodNext tree4 true) s := allNode _ test3_94 nextTree3_93 nextTree3_96
theorem nextTree3_91 : ∀ s ∈ t3_91.items, (goodNext tree4 true) s := allNode _ test3_91 nextTree3_88 nextTree3_94
theorem nextTree3_85 : ∀ s ∈ t3_85.items, (goodNext tree4 true) s := allNode _ test3_85 nextTree3_79 nextTree3_91
theorem nextTree3_73 : ∀ s ∈ t3_73.items, (goodNext tree4 true) s := allNode _ test3_73 nextTree3_61 nextTree3_85
theorem nextTree3_48 : ∀ s ∈ t3_48.items, (goodNext tree4 true) s := allNode _ test3_48 nextTree3_24 nextTree3_73
theorem nextTree3_98 : ∀ s ∈ t3_98.items, (goodNext tree4 true) s := allNode _ test3_98 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_100 : ∀ s ∈ t3_100.items, (goodNext tree4 true) s := allNode _ test3_100 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_99 : ∀ s ∈ t3_99.items, (goodNext tree4 true) s := allNode _ test3_99 nextTree3_98 nextTree3_100
theorem nextTree3_102 : ∀ s ∈ t3_102.items, (goodNext tree4 true) s := allNode _ test3_102 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_103 : ∀ s ∈ t3_103.items, (goodNext tree4 true) s := allNode _ test3_103 nextTree3_102 (allEmpty (goodNext tree4 true))
theorem nextTree3_101 : ∀ s ∈ t3_101.items, (goodNext tree4 true) s := allNode _ test3_101 nextTree3_99 nextTree3_103
theorem nextTree3_105 : ∀ s ∈ t3_105.items, (goodNext tree4 true) s := allNode _ test3_105 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_106 : ∀ s ∈ t3_106.items, (goodNext tree4 true) s := allNode _ test3_106 nextTree3_105 (allEmpty (goodNext tree4 true))
theorem nextTree3_108 : ∀ s ∈ t3_108.items, (goodNext tree4 true) s := allNode _ test3_108 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_109 : ∀ s ∈ t3_109.items, (goodNext tree4 true) s := allNode _ test3_109 nextTree3_108 (allEmpty (goodNext tree4 true))
theorem nextTree3_107 : ∀ s ∈ t3_107.items, (goodNext tree4 true) s := allNode _ test3_107 nextTree3_106 nextTree3_109
theorem nextTree3_104 : ∀ s ∈ t3_104.items, (goodNext tree4 true) s := allNode _ test3_104 nextTree3_101 nextTree3_107
theorem nextTree3_111 : ∀ s ∈ t3_111.items, (goodNext tree4 true) s := allNode _ test3_111 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_112 : ∀ s ∈ t3_112.items, (goodNext tree4 true) s := allNode _ test3_112 nextTree3_111 (allEmpty (goodNext tree4 true))
theorem nextTree3_114 : ∀ s ∈ t3_114.items, (goodNext tree4 true) s := allNode _ test3_114 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_115 : ∀ s ∈ t3_115.items, (goodNext tree4 true) s := allNode _ test3_115 nextTree3_114 (allEmpty (goodNext tree4 true))
theorem nextTree3_113 : ∀ s ∈ t3_113.items, (goodNext tree4 true) s := allNode _ test3_113 nextTree3_112 nextTree3_115
theorem nextTree3_117 : ∀ s ∈ t3_117.items, (goodNext tree4 true) s := allNode _ test3_117 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_118 : ∀ s ∈ t3_118.items, (goodNext tree4 true) s := allNode _ test3_118 nextTree3_117 (allEmpty (goodNext tree4 true))
theorem nextTree3_120 : ∀ s ∈ t3_120.items, (goodNext tree4 true) s := allNode _ test3_120 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_121 : ∀ s ∈ t3_121.items, (goodNext tree4 true) s := allNode _ test3_121 nextTree3_120 (allEmpty (goodNext tree4 true))
theorem nextTree3_119 : ∀ s ∈ t3_119.items, (goodNext tree4 true) s := allNode _ test3_119 nextTree3_118 nextTree3_121
theorem nextTree3_116 : ∀ s ∈ t3_116.items, (goodNext tree4 true) s := allNode _ test3_116 nextTree3_113 nextTree3_119
theorem nextTree3_110 : ∀ s ∈ t3_110.items, (goodNext tree4 true) s := allNode _ test3_110 nextTree3_104 nextTree3_116
theorem nextTree3_123 : ∀ s ∈ t3_123.items, (goodNext tree4 true) s := allNode _ test3_123 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_124 : ∀ s ∈ t3_124.items, (goodNext tree4 true) s := allNode _ test3_124 nextTree3_123 (allEmpty (goodNext tree4 true))
theorem nextTree3_126 : ∀ s ∈ t3_126.items, (goodNext tree4 true) s := allNode _ test3_126 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_127 : ∀ s ∈ t3_127.items, (goodNext tree4 true) s := allNode _ test3_127 nextTree3_126 (allEmpty (goodNext tree4 true))
theorem nextTree3_125 : ∀ s ∈ t3_125.items, (goodNext tree4 true) s := allNode _ test3_125 nextTree3_124 nextTree3_127
theorem nextTree3_129 : ∀ s ∈ t3_129.items, (goodNext tree4 true) s := allNode _ test3_129 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_130 : ∀ s ∈ t3_130.items, (goodNext tree4 true) s := allNode _ test3_130 nextTree3_129 (allEmpty (goodNext tree4 true))
theorem nextTree3_132 : ∀ s ∈ t3_132.items, (goodNext tree4 true) s := allNode _ test3_132 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_133 : ∀ s ∈ t3_133.items, (goodNext tree4 true) s := allNode _ test3_133 nextTree3_132 (allEmpty (goodNext tree4 true))
theorem nextTree3_131 : ∀ s ∈ t3_131.items, (goodNext tree4 true) s := allNode _ test3_131 nextTree3_130 nextTree3_133
theorem nextTree3_128 : ∀ s ∈ t3_128.items, (goodNext tree4 true) s := allNode _ test3_128 nextTree3_125 nextTree3_131
theorem nextTree3_135 : ∀ s ∈ t3_135.items, (goodNext tree4 true) s := allNode _ test3_135 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_136 : ∀ s ∈ t3_136.items, (goodNext tree4 true) s := allNode _ test3_136 nextTree3_135 (allEmpty (goodNext tree4 true))
theorem nextTree3_138 : ∀ s ∈ t3_138.items, (goodNext tree4 true) s := allNode _ test3_138 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_139 : ∀ s ∈ t3_139.items, (goodNext tree4 true) s := allNode _ test3_139 nextTree3_138 (allEmpty (goodNext tree4 true))
theorem nextTree3_137 : ∀ s ∈ t3_137.items, (goodNext tree4 true) s := allNode _ test3_137 nextTree3_136 nextTree3_139
theorem nextTree3_141 : ∀ s ∈ t3_141.items, (goodNext tree4 true) s := allNode _ test3_141 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_142 : ∀ s ∈ t3_142.items, (goodNext tree4 true) s := allNode _ test3_142 nextTree3_141 (allEmpty (goodNext tree4 true))
theorem nextTree3_144 : ∀ s ∈ t3_144.items, (goodNext tree4 true) s := allNode _ test3_144 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_145 : ∀ s ∈ t3_145.items, (goodNext tree4 true) s := allNode _ test3_145 nextTree3_144 (allEmpty (goodNext tree4 true))
theorem nextTree3_143 : ∀ s ∈ t3_143.items, (goodNext tree4 true) s := allNode _ test3_143 nextTree3_142 nextTree3_145
theorem nextTree3_140 : ∀ s ∈ t3_140.items, (goodNext tree4 true) s := allNode _ test3_140 nextTree3_137 nextTree3_143
theorem nextTree3_134 : ∀ s ∈ t3_134.items, (goodNext tree4 true) s := allNode _ test3_134 nextTree3_128 nextTree3_140
theorem nextTree3_122 : ∀ s ∈ t3_122.items, (goodNext tree4 true) s := allNode _ test3_122 nextTree3_110 nextTree3_134
theorem nextTree3_147 : ∀ s ∈ t3_147.items, (goodNext tree4 true) s := allNode _ test3_147 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_149 : ∀ s ∈ t3_149.items, (goodNext tree4 true) s := allNode _ test3_149 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_148 : ∀ s ∈ t3_148.items, (goodNext tree4 true) s := allNode _ test3_148 nextTree3_147 nextTree3_149
theorem nextTree3_151 : ∀ s ∈ t3_151.items, (goodNext tree4 true) s := allNode _ test3_151 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_152 : ∀ s ∈ t3_152.items, (goodNext tree4 true) s := allNode _ test3_152 nextTree3_151 (allEmpty (goodNext tree4 true))
theorem nextTree3_150 : ∀ s ∈ t3_150.items, (goodNext tree4 true) s := allNode _ test3_150 nextTree3_148 nextTree3_152
theorem nextTree3_154 : ∀ s ∈ t3_154.items, (goodNext tree4 true) s := allNode _ test3_154 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_155 : ∀ s ∈ t3_155.items, (goodNext tree4 true) s := allNode _ test3_155 nextTree3_154 (allEmpty (goodNext tree4 true))
theorem nextTree3_157 : ∀ s ∈ t3_157.items, (goodNext tree4 true) s := allNode _ test3_157 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_158 : ∀ s ∈ t3_158.items, (goodNext tree4 true) s := allNode _ test3_158 nextTree3_157 (allEmpty (goodNext tree4 true))
theorem nextTree3_156 : ∀ s ∈ t3_156.items, (goodNext tree4 true) s := allNode _ test3_156 nextTree3_155 nextTree3_158
theorem nextTree3_153 : ∀ s ∈ t3_153.items, (goodNext tree4 true) s := allNode _ test3_153 nextTree3_150 nextTree3_156
theorem nextTree3_160 : ∀ s ∈ t3_160.items, (goodNext tree4 true) s := allNode _ test3_160 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_161 : ∀ s ∈ t3_161.items, (goodNext tree4 true) s := allNode _ test3_161 nextTree3_160 (allEmpty (goodNext tree4 true))
theorem nextTree3_163 : ∀ s ∈ t3_163.items, (goodNext tree4 true) s := allNode _ test3_163 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_164 : ∀ s ∈ t3_164.items, (goodNext tree4 true) s := allNode _ test3_164 nextTree3_163 (allEmpty (goodNext tree4 true))
theorem nextTree3_162 : ∀ s ∈ t3_162.items, (goodNext tree4 true) s := allNode _ test3_162 nextTree3_161 nextTree3_164
theorem nextTree3_166 : ∀ s ∈ t3_166.items, (goodNext tree4 true) s := allNode _ test3_166 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_167 : ∀ s ∈ t3_167.items, (goodNext tree4 true) s := allNode _ test3_167 nextTree3_166 (allEmpty (goodNext tree4 true))
theorem nextTree3_169 : ∀ s ∈ t3_169.items, (goodNext tree4 true) s := allNode _ test3_169 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_170 : ∀ s ∈ t3_170.items, (goodNext tree4 true) s := allNode _ test3_170 nextTree3_169 (allEmpty (goodNext tree4 true))
theorem nextTree3_168 : ∀ s ∈ t3_168.items, (goodNext tree4 true) s := allNode _ test3_168 nextTree3_167 nextTree3_170
theorem nextTree3_165 : ∀ s ∈ t3_165.items, (goodNext tree4 true) s := allNode _ test3_165 nextTree3_162 nextTree3_168
theorem nextTree3_159 : ∀ s ∈ t3_159.items, (goodNext tree4 true) s := allNode _ test3_159 nextTree3_153 nextTree3_165
theorem nextTree3_172 : ∀ s ∈ t3_172.items, (goodNext tree4 true) s := allNode _ test3_172 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_173 : ∀ s ∈ t3_173.items, (goodNext tree4 true) s := allNode _ test3_173 nextTree3_172 (allEmpty (goodNext tree4 true))
theorem nextTree3_175 : ∀ s ∈ t3_175.items, (goodNext tree4 true) s := allNode _ test3_175 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_176 : ∀ s ∈ t3_176.items, (goodNext tree4 true) s := allNode _ test3_176 nextTree3_175 (allEmpty (goodNext tree4 true))
theorem nextTree3_174 : ∀ s ∈ t3_174.items, (goodNext tree4 true) s := allNode _ test3_174 nextTree3_173 nextTree3_176
theorem nextTree3_178 : ∀ s ∈ t3_178.items, (goodNext tree4 true) s := allNode _ test3_178 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_179 : ∀ s ∈ t3_179.items, (goodNext tree4 true) s := allNode _ test3_179 nextTree3_178 (allEmpty (goodNext tree4 true))
theorem nextTree3_181 : ∀ s ∈ t3_181.items, (goodNext tree4 true) s := allNode _ test3_181 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_182 : ∀ s ∈ t3_182.items, (goodNext tree4 true) s := allNode _ test3_182 nextTree3_181 (allEmpty (goodNext tree4 true))
theorem nextTree3_180 : ∀ s ∈ t3_180.items, (goodNext tree4 true) s := allNode _ test3_180 nextTree3_179 nextTree3_182
theorem nextTree3_177 : ∀ s ∈ t3_177.items, (goodNext tree4 true) s := allNode _ test3_177 nextTree3_174 nextTree3_180
theorem nextTree3_184 : ∀ s ∈ t3_184.items, (goodNext tree4 true) s := allNode _ test3_184 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_185 : ∀ s ∈ t3_185.items, (goodNext tree4 true) s := allNode _ test3_185 nextTree3_184 (allEmpty (goodNext tree4 true))
theorem nextTree3_187 : ∀ s ∈ t3_187.items, (goodNext tree4 true) s := allNode _ test3_187 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_188 : ∀ s ∈ t3_188.items, (goodNext tree4 true) s := allNode _ test3_188 nextTree3_187 (allEmpty (goodNext tree4 true))
theorem nextTree3_186 : ∀ s ∈ t3_186.items, (goodNext tree4 true) s := allNode _ test3_186 nextTree3_185 nextTree3_188
theorem nextTree3_190 : ∀ s ∈ t3_190.items, (goodNext tree4 true) s := allNode _ test3_190 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_191 : ∀ s ∈ t3_191.items, (goodNext tree4 true) s := allNode _ test3_191 nextTree3_190 (allEmpty (goodNext tree4 true))
theorem nextTree3_193 : ∀ s ∈ t3_193.items, (goodNext tree4 true) s := allNode _ test3_193 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_194 : ∀ s ∈ t3_194.items, (goodNext tree4 true) s := allNode _ test3_194 nextTree3_193 (allEmpty (goodNext tree4 true))
theorem nextTree3_192 : ∀ s ∈ t3_192.items, (goodNext tree4 true) s := allNode _ test3_192 nextTree3_191 nextTree3_194
theorem nextTree3_189 : ∀ s ∈ t3_189.items, (goodNext tree4 true) s := allNode _ test3_189 nextTree3_186 nextTree3_192
theorem nextTree3_183 : ∀ s ∈ t3_183.items, (goodNext tree4 true) s := allNode _ test3_183 nextTree3_177 nextTree3_189
theorem nextTree3_171 : ∀ s ∈ t3_171.items, (goodNext tree4 true) s := allNode _ test3_171 nextTree3_159 nextTree3_183
theorem nextTree3_146 : ∀ s ∈ t3_146.items, (goodNext tree4 true) s := allNode _ test3_146 nextTree3_122 nextTree3_171
theorem nextTree3_97 : ∀ s ∈ t3_97.items, (goodNext tree4 true) s := allNode _ test3_97 nextTree3_48 nextTree3_146
theorem nextTree3_196 : ∀ s ∈ t3_196.items, (goodNext tree4 true) s := allNode _ test3_196 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_198 : ∀ s ∈ t3_198.items, (goodNext tree4 true) s := allNode _ test3_198 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_197 : ∀ s ∈ t3_197.items, (goodNext tree4 true) s := allNode _ test3_197 nextTree3_196 nextTree3_198
theorem nextTree3_200 : ∀ s ∈ t3_200.items, (goodNext tree4 true) s := allNode _ test3_200 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_201 : ∀ s ∈ t3_201.items, (goodNext tree4 true) s := allNode _ test3_201 nextTree3_200 (allEmpty (goodNext tree4 true))
theorem nextTree3_199 : ∀ s ∈ t3_199.items, (goodNext tree4 true) s := allNode _ test3_199 nextTree3_197 nextTree3_201
theorem nextTree3_203 : ∀ s ∈ t3_203.items, (goodNext tree4 true) s := allNode _ test3_203 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_204 : ∀ s ∈ t3_204.items, (goodNext tree4 true) s := allNode _ test3_204 nextTree3_203 (allEmpty (goodNext tree4 true))
theorem nextTree3_206 : ∀ s ∈ t3_206.items, (goodNext tree4 true) s := allNode _ test3_206 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_207 : ∀ s ∈ t3_207.items, (goodNext tree4 true) s := allNode _ test3_207 nextTree3_206 (allEmpty (goodNext tree4 true))
theorem nextTree3_205 : ∀ s ∈ t3_205.items, (goodNext tree4 true) s := allNode _ test3_205 nextTree3_204 nextTree3_207
theorem nextTree3_202 : ∀ s ∈ t3_202.items, (goodNext tree4 true) s := allNode _ test3_202 nextTree3_199 nextTree3_205
theorem nextTree3_209 : ∀ s ∈ t3_209.items, (goodNext tree4 true) s := allNode _ test3_209 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_210 : ∀ s ∈ t3_210.items, (goodNext tree4 true) s := allNode _ test3_210 nextTree3_209 (allEmpty (goodNext tree4 true))
theorem nextTree3_212 : ∀ s ∈ t3_212.items, (goodNext tree4 true) s := allNode _ test3_212 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_213 : ∀ s ∈ t3_213.items, (goodNext tree4 true) s := allNode _ test3_213 nextTree3_212 (allEmpty (goodNext tree4 true))
theorem nextTree3_211 : ∀ s ∈ t3_211.items, (goodNext tree4 true) s := allNode _ test3_211 nextTree3_210 nextTree3_213
theorem nextTree3_215 : ∀ s ∈ t3_215.items, (goodNext tree4 true) s := allNode _ test3_215 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_216 : ∀ s ∈ t3_216.items, (goodNext tree4 true) s := allNode _ test3_216 nextTree3_215 (allEmpty (goodNext tree4 true))
theorem nextTree3_218 : ∀ s ∈ t3_218.items, (goodNext tree4 true) s := allNode _ test3_218 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_219 : ∀ s ∈ t3_219.items, (goodNext tree4 true) s := allNode _ test3_219 nextTree3_218 (allEmpty (goodNext tree4 true))
theorem nextTree3_217 : ∀ s ∈ t3_217.items, (goodNext tree4 true) s := allNode _ test3_217 nextTree3_216 nextTree3_219
theorem nextTree3_214 : ∀ s ∈ t3_214.items, (goodNext tree4 true) s := allNode _ test3_214 nextTree3_211 nextTree3_217
theorem nextTree3_208 : ∀ s ∈ t3_208.items, (goodNext tree4 true) s := allNode _ test3_208 nextTree3_202 nextTree3_214
theorem nextTree3_221 : ∀ s ∈ t3_221.items, (goodNext tree4 true) s := allNode _ test3_221 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_222 : ∀ s ∈ t3_222.items, (goodNext tree4 true) s := allNode _ test3_222 nextTree3_221 (allEmpty (goodNext tree4 true))
theorem nextTree3_224 : ∀ s ∈ t3_224.items, (goodNext tree4 true) s := allNode _ test3_224 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_225 : ∀ s ∈ t3_225.items, (goodNext tree4 true) s := allNode _ test3_225 nextTree3_224 (allEmpty (goodNext tree4 true))
theorem nextTree3_223 : ∀ s ∈ t3_223.items, (goodNext tree4 true) s := allNode _ test3_223 nextTree3_222 nextTree3_225
theorem nextTree3_227 : ∀ s ∈ t3_227.items, (goodNext tree4 true) s := allNode _ test3_227 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_228 : ∀ s ∈ t3_228.items, (goodNext tree4 true) s := allNode _ test3_228 nextTree3_227 (allEmpty (goodNext tree4 true))
theorem nextTree3_230 : ∀ s ∈ t3_230.items, (goodNext tree4 true) s := allNode _ test3_230 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_231 : ∀ s ∈ t3_231.items, (goodNext tree4 true) s := allNode _ test3_231 nextTree3_230 (allEmpty (goodNext tree4 true))
theorem nextTree3_229 : ∀ s ∈ t3_229.items, (goodNext tree4 true) s := allNode _ test3_229 nextTree3_228 nextTree3_231
theorem nextTree3_226 : ∀ s ∈ t3_226.items, (goodNext tree4 true) s := allNode _ test3_226 nextTree3_223 nextTree3_229
theorem nextTree3_233 : ∀ s ∈ t3_233.items, (goodNext tree4 true) s := allNode _ test3_233 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_234 : ∀ s ∈ t3_234.items, (goodNext tree4 true) s := allNode _ test3_234 nextTree3_233 (allEmpty (goodNext tree4 true))
theorem nextTree3_236 : ∀ s ∈ t3_236.items, (goodNext tree4 true) s := allNode _ test3_236 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_237 : ∀ s ∈ t3_237.items, (goodNext tree4 true) s := allNode _ test3_237 nextTree3_236 (allEmpty (goodNext tree4 true))
theorem nextTree3_235 : ∀ s ∈ t3_235.items, (goodNext tree4 true) s := allNode _ test3_235 nextTree3_234 nextTree3_237
theorem nextTree3_239 : ∀ s ∈ t3_239.items, (goodNext tree4 true) s := allNode _ test3_239 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_240 : ∀ s ∈ t3_240.items, (goodNext tree4 true) s := allNode _ test3_240 nextTree3_239 (allEmpty (goodNext tree4 true))
theorem nextTree3_242 : ∀ s ∈ t3_242.items, (goodNext tree4 true) s := allNode _ test3_242 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_243 : ∀ s ∈ t3_243.items, (goodNext tree4 true) s := allNode _ test3_243 nextTree3_242 (allEmpty (goodNext tree4 true))
theorem nextTree3_241 : ∀ s ∈ t3_241.items, (goodNext tree4 true) s := allNode _ test3_241 nextTree3_240 nextTree3_243
theorem nextTree3_238 : ∀ s ∈ t3_238.items, (goodNext tree4 true) s := allNode _ test3_238 nextTree3_235 nextTree3_241
theorem nextTree3_232 : ∀ s ∈ t3_232.items, (goodNext tree4 true) s := allNode _ test3_232 nextTree3_226 nextTree3_238
theorem nextTree3_220 : ∀ s ∈ t3_220.items, (goodNext tree4 true) s := allNode _ test3_220 nextTree3_208 nextTree3_232
theorem nextTree3_245 : ∀ s ∈ t3_245.items, (goodNext tree4 true) s := allNode _ test3_245 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_247 : ∀ s ∈ t3_247.items, (goodNext tree4 true) s := allNode _ test3_247 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_246 : ∀ s ∈ t3_246.items, (goodNext tree4 true) s := allNode _ test3_246 nextTree3_245 nextTree3_247
theorem nextTree3_249 : ∀ s ∈ t3_249.items, (goodNext tree4 true) s := allNode _ test3_249 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_250 : ∀ s ∈ t3_250.items, (goodNext tree4 true) s := allNode _ test3_250 nextTree3_249 (allEmpty (goodNext tree4 true))
theorem nextTree3_248 : ∀ s ∈ t3_248.items, (goodNext tree4 true) s := allNode _ test3_248 nextTree3_246 nextTree3_250
theorem nextTree3_252 : ∀ s ∈ t3_252.items, (goodNext tree4 true) s := allNode _ test3_252 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_253 : ∀ s ∈ t3_253.items, (goodNext tree4 true) s := allNode _ test3_253 nextTree3_252 (allEmpty (goodNext tree4 true))
theorem nextTree3_255 : ∀ s ∈ t3_255.items, (goodNext tree4 true) s := allNode _ test3_255 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_256 : ∀ s ∈ t3_256.items, (goodNext tree4 true) s := allNode _ test3_256 nextTree3_255 (allEmpty (goodNext tree4 true))
theorem nextTree3_254 : ∀ s ∈ t3_254.items, (goodNext tree4 true) s := allNode _ test3_254 nextTree3_253 nextTree3_256
theorem nextTree3_251 : ∀ s ∈ t3_251.items, (goodNext tree4 true) s := allNode _ test3_251 nextTree3_248 nextTree3_254
theorem nextTree3_258 : ∀ s ∈ t3_258.items, (goodNext tree4 true) s := allNode _ test3_258 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_259 : ∀ s ∈ t3_259.items, (goodNext tree4 true) s := allNode _ test3_259 nextTree3_258 (allEmpty (goodNext tree4 true))
theorem nextTree3_261 : ∀ s ∈ t3_261.items, (goodNext tree4 true) s := allNode _ test3_261 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_262 : ∀ s ∈ t3_262.items, (goodNext tree4 true) s := allNode _ test3_262 nextTree3_261 (allEmpty (goodNext tree4 true))
theorem nextTree3_260 : ∀ s ∈ t3_260.items, (goodNext tree4 true) s := allNode _ test3_260 nextTree3_259 nextTree3_262
theorem nextTree3_264 : ∀ s ∈ t3_264.items, (goodNext tree4 true) s := allNode _ test3_264 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_265 : ∀ s ∈ t3_265.items, (goodNext tree4 true) s := allNode _ test3_265 nextTree3_264 (allEmpty (goodNext tree4 true))
theorem nextTree3_267 : ∀ s ∈ t3_267.items, (goodNext tree4 true) s := allNode _ test3_267 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_268 : ∀ s ∈ t3_268.items, (goodNext tree4 true) s := allNode _ test3_268 nextTree3_267 (allEmpty (goodNext tree4 true))
theorem nextTree3_266 : ∀ s ∈ t3_266.items, (goodNext tree4 true) s := allNode _ test3_266 nextTree3_265 nextTree3_268
theorem nextTree3_263 : ∀ s ∈ t3_263.items, (goodNext tree4 true) s := allNode _ test3_263 nextTree3_260 nextTree3_266
theorem nextTree3_257 : ∀ s ∈ t3_257.items, (goodNext tree4 true) s := allNode _ test3_257 nextTree3_251 nextTree3_263
theorem nextTree3_270 : ∀ s ∈ t3_270.items, (goodNext tree4 true) s := allNode _ test3_270 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_271 : ∀ s ∈ t3_271.items, (goodNext tree4 true) s := allNode _ test3_271 nextTree3_270 (allEmpty (goodNext tree4 true))
theorem nextTree3_273 : ∀ s ∈ t3_273.items, (goodNext tree4 true) s := allNode _ test3_273 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_274 : ∀ s ∈ t3_274.items, (goodNext tree4 true) s := allNode _ test3_274 nextTree3_273 (allEmpty (goodNext tree4 true))
theorem nextTree3_272 : ∀ s ∈ t3_272.items, (goodNext tree4 true) s := allNode _ test3_272 nextTree3_271 nextTree3_274
theorem nextTree3_276 : ∀ s ∈ t3_276.items, (goodNext tree4 true) s := allNode _ test3_276 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_277 : ∀ s ∈ t3_277.items, (goodNext tree4 true) s := allNode _ test3_277 nextTree3_276 (allEmpty (goodNext tree4 true))
theorem nextTree3_279 : ∀ s ∈ t3_279.items, (goodNext tree4 true) s := allNode _ test3_279 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_280 : ∀ s ∈ t3_280.items, (goodNext tree4 true) s := allNode _ test3_280 nextTree3_279 (allEmpty (goodNext tree4 true))
theorem nextTree3_278 : ∀ s ∈ t3_278.items, (goodNext tree4 true) s := allNode _ test3_278 nextTree3_277 nextTree3_280
theorem nextTree3_275 : ∀ s ∈ t3_275.items, (goodNext tree4 true) s := allNode _ test3_275 nextTree3_272 nextTree3_278
theorem nextTree3_282 : ∀ s ∈ t3_282.items, (goodNext tree4 true) s := allNode _ test3_282 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_283 : ∀ s ∈ t3_283.items, (goodNext tree4 true) s := allNode _ test3_283 nextTree3_282 (allEmpty (goodNext tree4 true))
theorem nextTree3_285 : ∀ s ∈ t3_285.items, (goodNext tree4 true) s := allNode _ test3_285 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_286 : ∀ s ∈ t3_286.items, (goodNext tree4 true) s := allNode _ test3_286 nextTree3_285 (allEmpty (goodNext tree4 true))
theorem nextTree3_284 : ∀ s ∈ t3_284.items, (goodNext tree4 true) s := allNode _ test3_284 nextTree3_283 nextTree3_286
theorem nextTree3_288 : ∀ s ∈ t3_288.items, (goodNext tree4 true) s := allNode _ test3_288 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_289 : ∀ s ∈ t3_289.items, (goodNext tree4 true) s := allNode _ test3_289 nextTree3_288 (allEmpty (goodNext tree4 true))
theorem nextTree3_291 : ∀ s ∈ t3_291.items, (goodNext tree4 true) s := allNode _ test3_291 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_292 : ∀ s ∈ t3_292.items, (goodNext tree4 true) s := allNode _ test3_292 nextTree3_291 (allEmpty (goodNext tree4 true))
theorem nextTree3_290 : ∀ s ∈ t3_290.items, (goodNext tree4 true) s := allNode _ test3_290 nextTree3_289 nextTree3_292
theorem nextTree3_287 : ∀ s ∈ t3_287.items, (goodNext tree4 true) s := allNode _ test3_287 nextTree3_284 nextTree3_290
theorem nextTree3_281 : ∀ s ∈ t3_281.items, (goodNext tree4 true) s := allNode _ test3_281 nextTree3_275 nextTree3_287
theorem nextTree3_269 : ∀ s ∈ t3_269.items, (goodNext tree4 true) s := allNode _ test3_269 nextTree3_257 nextTree3_281
theorem nextTree3_244 : ∀ s ∈ t3_244.items, (goodNext tree4 true) s := allNode _ test3_244 nextTree3_220 nextTree3_269
theorem nextTree3_294 : ∀ s ∈ t3_294.items, (goodNext tree4 true) s := allNode _ test3_294 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_296 : ∀ s ∈ t3_296.items, (goodNext tree4 true) s := allNode _ test3_296 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_295 : ∀ s ∈ t3_295.items, (goodNext tree4 true) s := allNode _ test3_295 nextTree3_294 nextTree3_296
theorem nextTree3_298 : ∀ s ∈ t3_298.items, (goodNext tree4 true) s := allNode _ test3_298 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_299 : ∀ s ∈ t3_299.items, (goodNext tree4 true) s := allNode _ test3_299 nextTree3_298 (allEmpty (goodNext tree4 true))
theorem nextTree3_297 : ∀ s ∈ t3_297.items, (goodNext tree4 true) s := allNode _ test3_297 nextTree3_295 nextTree3_299
theorem nextTree3_301 : ∀ s ∈ t3_301.items, (goodNext tree4 true) s := allNode _ test3_301 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_302 : ∀ s ∈ t3_302.items, (goodNext tree4 true) s := allNode _ test3_302 nextTree3_301 (allEmpty (goodNext tree4 true))
theorem nextTree3_304 : ∀ s ∈ t3_304.items, (goodNext tree4 true) s := allNode _ test3_304 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_305 : ∀ s ∈ t3_305.items, (goodNext tree4 true) s := allNode _ test3_305 nextTree3_304 (allEmpty (goodNext tree4 true))
theorem nextTree3_303 : ∀ s ∈ t3_303.items, (goodNext tree4 true) s := allNode _ test3_303 nextTree3_302 nextTree3_305
theorem nextTree3_300 : ∀ s ∈ t3_300.items, (goodNext tree4 true) s := allNode _ test3_300 nextTree3_297 nextTree3_303
theorem nextTree3_307 : ∀ s ∈ t3_307.items, (goodNext tree4 true) s := allNode _ test3_307 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_308 : ∀ s ∈ t3_308.items, (goodNext tree4 true) s := allNode _ test3_308 nextTree3_307 (allEmpty (goodNext tree4 true))
theorem nextTree3_310 : ∀ s ∈ t3_310.items, (goodNext tree4 true) s := allNode _ test3_310 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_311 : ∀ s ∈ t3_311.items, (goodNext tree4 true) s := allNode _ test3_311 nextTree3_310 (allEmpty (goodNext tree4 true))
theorem nextTree3_309 : ∀ s ∈ t3_309.items, (goodNext tree4 true) s := allNode _ test3_309 nextTree3_308 nextTree3_311
theorem nextTree3_313 : ∀ s ∈ t3_313.items, (goodNext tree4 true) s := allNode _ test3_313 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_314 : ∀ s ∈ t3_314.items, (goodNext tree4 true) s := allNode _ test3_314 nextTree3_313 (allEmpty (goodNext tree4 true))
theorem nextTree3_316 : ∀ s ∈ t3_316.items, (goodNext tree4 true) s := allNode _ test3_316 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_317 : ∀ s ∈ t3_317.items, (goodNext tree4 true) s := allNode _ test3_317 nextTree3_316 (allEmpty (goodNext tree4 true))
theorem nextTree3_315 : ∀ s ∈ t3_315.items, (goodNext tree4 true) s := allNode _ test3_315 nextTree3_314 nextTree3_317
theorem nextTree3_312 : ∀ s ∈ t3_312.items, (goodNext tree4 true) s := allNode _ test3_312 nextTree3_309 nextTree3_315
theorem nextTree3_306 : ∀ s ∈ t3_306.items, (goodNext tree4 true) s := allNode _ test3_306 nextTree3_300 nextTree3_312
theorem nextTree3_319 : ∀ s ∈ t3_319.items, (goodNext tree4 true) s := allNode _ test3_319 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_320 : ∀ s ∈ t3_320.items, (goodNext tree4 true) s := allNode _ test3_320 nextTree3_319 (allEmpty (goodNext tree4 true))
theorem nextTree3_322 : ∀ s ∈ t3_322.items, (goodNext tree4 true) s := allNode _ test3_322 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_323 : ∀ s ∈ t3_323.items, (goodNext tree4 true) s := allNode _ test3_323 nextTree3_322 (allEmpty (goodNext tree4 true))
theorem nextTree3_321 : ∀ s ∈ t3_321.items, (goodNext tree4 true) s := allNode _ test3_321 nextTree3_320 nextTree3_323
theorem nextTree3_325 : ∀ s ∈ t3_325.items, (goodNext tree4 true) s := allNode _ test3_325 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_326 : ∀ s ∈ t3_326.items, (goodNext tree4 true) s := allNode _ test3_326 nextTree3_325 (allEmpty (goodNext tree4 true))
theorem nextTree3_328 : ∀ s ∈ t3_328.items, (goodNext tree4 true) s := allNode _ test3_328 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_329 : ∀ s ∈ t3_329.items, (goodNext tree4 true) s := allNode _ test3_329 nextTree3_328 (allEmpty (goodNext tree4 true))
theorem nextTree3_327 : ∀ s ∈ t3_327.items, (goodNext tree4 true) s := allNode _ test3_327 nextTree3_326 nextTree3_329
theorem nextTree3_324 : ∀ s ∈ t3_324.items, (goodNext tree4 true) s := allNode _ test3_324 nextTree3_321 nextTree3_327
theorem nextTree3_331 : ∀ s ∈ t3_331.items, (goodNext tree4 true) s := allNode _ test3_331 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_332 : ∀ s ∈ t3_332.items, (goodNext tree4 true) s := allNode _ test3_332 nextTree3_331 (allEmpty (goodNext tree4 true))
theorem nextTree3_334 : ∀ s ∈ t3_334.items, (goodNext tree4 true) s := allNode _ test3_334 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_335 : ∀ s ∈ t3_335.items, (goodNext tree4 true) s := allNode _ test3_335 nextTree3_334 (allEmpty (goodNext tree4 true))
theorem nextTree3_333 : ∀ s ∈ t3_333.items, (goodNext tree4 true) s := allNode _ test3_333 nextTree3_332 nextTree3_335
theorem nextTree3_337 : ∀ s ∈ t3_337.items, (goodNext tree4 true) s := allNode _ test3_337 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_338 : ∀ s ∈ t3_338.items, (goodNext tree4 true) s := allNode _ test3_338 nextTree3_337 (allEmpty (goodNext tree4 true))
theorem nextTree3_340 : ∀ s ∈ t3_340.items, (goodNext tree4 true) s := allNode _ test3_340 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_341 : ∀ s ∈ t3_341.items, (goodNext tree4 true) s := allNode _ test3_341 nextTree3_340 (allEmpty (goodNext tree4 true))
theorem nextTree3_339 : ∀ s ∈ t3_339.items, (goodNext tree4 true) s := allNode _ test3_339 nextTree3_338 nextTree3_341
theorem nextTree3_336 : ∀ s ∈ t3_336.items, (goodNext tree4 true) s := allNode _ test3_336 nextTree3_333 nextTree3_339
theorem nextTree3_330 : ∀ s ∈ t3_330.items, (goodNext tree4 true) s := allNode _ test3_330 nextTree3_324 nextTree3_336
theorem nextTree3_318 : ∀ s ∈ t3_318.items, (goodNext tree4 true) s := allNode _ test3_318 nextTree3_306 nextTree3_330
theorem nextTree3_343 : ∀ s ∈ t3_343.items, (goodNext tree4 true) s := allNode _ test3_343 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_345 : ∀ s ∈ t3_345.items, (goodNext tree4 true) s := allNode _ test3_345 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_344 : ∀ s ∈ t3_344.items, (goodNext tree4 true) s := allNode _ test3_344 nextTree3_343 nextTree3_345
theorem nextTree3_347 : ∀ s ∈ t3_347.items, (goodNext tree4 true) s := allNode _ test3_347 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_348 : ∀ s ∈ t3_348.items, (goodNext tree4 true) s := allNode _ test3_348 nextTree3_347 (allEmpty (goodNext tree4 true))
theorem nextTree3_346 : ∀ s ∈ t3_346.items, (goodNext tree4 true) s := allNode _ test3_346 nextTree3_344 nextTree3_348
theorem nextTree3_350 : ∀ s ∈ t3_350.items, (goodNext tree4 true) s := allNode _ test3_350 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_351 : ∀ s ∈ t3_351.items, (goodNext tree4 true) s := allNode _ test3_351 nextTree3_350 (allEmpty (goodNext tree4 true))
theorem nextTree3_353 : ∀ s ∈ t3_353.items, (goodNext tree4 true) s := allNode _ test3_353 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_354 : ∀ s ∈ t3_354.items, (goodNext tree4 true) s := allNode _ test3_354 nextTree3_353 (allEmpty (goodNext tree4 true))
theorem nextTree3_352 : ∀ s ∈ t3_352.items, (goodNext tree4 true) s := allNode _ test3_352 nextTree3_351 nextTree3_354
theorem nextTree3_349 : ∀ s ∈ t3_349.items, (goodNext tree4 true) s := allNode _ test3_349 nextTree3_346 nextTree3_352
theorem nextTree3_356 : ∀ s ∈ t3_356.items, (goodNext tree4 true) s := allNode _ test3_356 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_357 : ∀ s ∈ t3_357.items, (goodNext tree4 true) s := allNode _ test3_357 nextTree3_356 (allEmpty (goodNext tree4 true))
theorem nextTree3_359 : ∀ s ∈ t3_359.items, (goodNext tree4 true) s := allNode _ test3_359 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_360 : ∀ s ∈ t3_360.items, (goodNext tree4 true) s := allNode _ test3_360 nextTree3_359 (allEmpty (goodNext tree4 true))
theorem nextTree3_358 : ∀ s ∈ t3_358.items, (goodNext tree4 true) s := allNode _ test3_358 nextTree3_357 nextTree3_360
theorem nextTree3_362 : ∀ s ∈ t3_362.items, (goodNext tree4 true) s := allNode _ test3_362 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_363 : ∀ s ∈ t3_363.items, (goodNext tree4 true) s := allNode _ test3_363 nextTree3_362 (allEmpty (goodNext tree4 true))
theorem nextTree3_365 : ∀ s ∈ t3_365.items, (goodNext tree4 true) s := allNode _ test3_365 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_366 : ∀ s ∈ t3_366.items, (goodNext tree4 true) s := allNode _ test3_366 nextTree3_365 (allEmpty (goodNext tree4 true))
theorem nextTree3_364 : ∀ s ∈ t3_364.items, (goodNext tree4 true) s := allNode _ test3_364 nextTree3_363 nextTree3_366
theorem nextTree3_361 : ∀ s ∈ t3_361.items, (goodNext tree4 true) s := allNode _ test3_361 nextTree3_358 nextTree3_364
theorem nextTree3_355 : ∀ s ∈ t3_355.items, (goodNext tree4 true) s := allNode _ test3_355 nextTree3_349 nextTree3_361
theorem nextTree3_368 : ∀ s ∈ t3_368.items, (goodNext tree4 true) s := allNode _ test3_368 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_369 : ∀ s ∈ t3_369.items, (goodNext tree4 true) s := allNode _ test3_369 nextTree3_368 (allEmpty (goodNext tree4 true))
theorem nextTree3_371 : ∀ s ∈ t3_371.items, (goodNext tree4 true) s := allNode _ test3_371 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_372 : ∀ s ∈ t3_372.items, (goodNext tree4 true) s := allNode _ test3_372 nextTree3_371 (allEmpty (goodNext tree4 true))
theorem nextTree3_370 : ∀ s ∈ t3_370.items, (goodNext tree4 true) s := allNode _ test3_370 nextTree3_369 nextTree3_372
theorem nextTree3_374 : ∀ s ∈ t3_374.items, (goodNext tree4 true) s := allNode _ test3_374 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_375 : ∀ s ∈ t3_375.items, (goodNext tree4 true) s := allNode _ test3_375 nextTree3_374 (allEmpty (goodNext tree4 true))
theorem nextTree3_377 : ∀ s ∈ t3_377.items, (goodNext tree4 true) s := allNode _ test3_377 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_378 : ∀ s ∈ t3_378.items, (goodNext tree4 true) s := allNode _ test3_378 nextTree3_377 (allEmpty (goodNext tree4 true))
theorem nextTree3_376 : ∀ s ∈ t3_376.items, (goodNext tree4 true) s := allNode _ test3_376 nextTree3_375 nextTree3_378
theorem nextTree3_373 : ∀ s ∈ t3_373.items, (goodNext tree4 true) s := allNode _ test3_373 nextTree3_370 nextTree3_376
theorem nextTree3_380 : ∀ s ∈ t3_380.items, (goodNext tree4 true) s := allNode _ test3_380 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_381 : ∀ s ∈ t3_381.items, (goodNext tree4 true) s := allNode _ test3_381 nextTree3_380 (allEmpty (goodNext tree4 true))
theorem nextTree3_383 : ∀ s ∈ t3_383.items, (goodNext tree4 true) s := allNode _ test3_383 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_384 : ∀ s ∈ t3_384.items, (goodNext tree4 true) s := allNode _ test3_384 nextTree3_383 (allEmpty (goodNext tree4 true))
theorem nextTree3_382 : ∀ s ∈ t3_382.items, (goodNext tree4 true) s := allNode _ test3_382 nextTree3_381 nextTree3_384
theorem nextTree3_386 : ∀ s ∈ t3_386.items, (goodNext tree4 true) s := allNode _ test3_386 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_387 : ∀ s ∈ t3_387.items, (goodNext tree4 true) s := allNode _ test3_387 nextTree3_386 (allEmpty (goodNext tree4 true))
theorem nextTree3_389 : ∀ s ∈ t3_389.items, (goodNext tree4 true) s := allNode _ test3_389 (allEmpty (goodNext tree4 true)) (allEmpty (goodNext tree4 true))
theorem nextTree3_390 : ∀ s ∈ t3_390.items, (goodNext tree4 true) s := allNode _ test3_390 nextTree3_389 (allEmpty (goodNext tree4 true))
theorem nextTree3_388 : ∀ s ∈ t3_388.items, (goodNext tree4 true) s := allNode _ test3_388 nextTree3_387 nextTree3_390
theorem nextTree3_385 : ∀ s ∈ t3_385.items, (goodNext tree4 true) s := allNode _ test3_385 nextTree3_382 nextTree3_388
theorem nextTree3_379 : ∀ s ∈ t3_379.items, (goodNext tree4 true) s := allNode _ test3_379 nextTree3_373 nextTree3_385
theorem nextTree3_367 : ∀ s ∈ t3_367.items, (goodNext tree4 true) s := allNode _ test3_367 nextTree3_355 nextTree3_379
theorem nextTree3_342 : ∀ s ∈ t3_342.items, (goodNext tree4 true) s := allNode _ test3_342 nextTree3_318 nextTree3_367
theorem nextTree3_293 : ∀ s ∈ t3_293.items, (goodNext tree4 true) s := allNode _ test3_293 nextTree3_244 nextTree3_342
theorem nextTree3_195 : ∀ s ∈ t3_195.items, (goodNext tree4 true) s := allNode _ test3_195 nextTree3_97 nextTree3_293
theorem next3 : ∀ s∈tree3.items,goodNext tree4 true s := nextTree3_195
theorem filter3_0 : (fun s => paired s → tree4.has s (stamp s)=true) s3_0 := by decide +kernel
theorem filter3_1 : (fun s => paired s → tree4.has s (stamp s)=true) s3_1 := by decide +kernel
theorem filter3_2 : (fun s => paired s → tree4.has s (stamp s)=true) s3_2 := by decide +kernel
theorem filter3_3 : (fun s => paired s → tree4.has s (stamp s)=true) s3_3 := by decide +kernel
theorem filter3_4 : (fun s => paired s → tree4.has s (stamp s)=true) s3_4 := by decide +kernel
theorem filter3_5 : (fun s => paired s → tree4.has s (stamp s)=true) s3_5 := by decide +kernel
theorem filter3_6 : (fun s => paired s → tree4.has s (stamp s)=true) s3_6 := by decide +kernel
theorem filter3_7 : (fun s => paired s → tree4.has s (stamp s)=true) s3_7 := by decide +kernel
theorem filter3_8 : (fun s => paired s → tree4.has s (stamp s)=true) s3_8 := by decide +kernel
theorem filter3_9 : (fun s => paired s → tree4.has s (stamp s)=true) s3_9 := by decide +kernel
theorem filter3_10 : (fun s => paired s → tree4.has s (stamp s)=true) s3_10 := by decide +kernel
theorem filter3_11 : (fun s => paired s → tree4.has s (stamp s)=true) s3_11 := by decide +kernel
theorem filter3_12 : (fun s => paired s → tree4.has s (stamp s)=true) s3_12 := by decide +kernel
theorem filter3_13 : (fun s => paired s → tree4.has s (stamp s)=true) s3_13 := by decide +kernel
theorem filter3_14 : (fun s => paired s → tree4.has s (stamp s)=true) s3_14 := by decide +kernel
theorem filter3_15 : (fun s => paired s → tree4.has s (stamp s)=true) s3_15 := by decide +kernel
theorem filter3_16 : (fun s => paired s → tree4.has s (stamp s)=true) s3_16 := by decide +kernel
theorem filter3_17 : (fun s => paired s → tree4.has s (stamp s)=true) s3_17 := by decide +kernel
theorem filter3_18 : (fun s => paired s → tree4.has s (stamp s)=true) s3_18 := by decide +kernel
theorem filter3_19 : (fun s => paired s → tree4.has s (stamp s)=true) s3_19 := by decide +kernel
theorem filter3_20 : (fun s => paired s → tree4.has s (stamp s)=true) s3_20 := by decide +kernel
theorem filter3_21 : (fun s => paired s → tree4.has s (stamp s)=true) s3_21 := by decide +kernel
theorem filter3_22 : (fun s => paired s → tree4.has s (stamp s)=true) s3_22 := by decide +kernel
theorem filter3_23 : (fun s => paired s → tree4.has s (stamp s)=true) s3_23 := by decide +kernel
theorem filter3_24 : (fun s => paired s → tree4.has s (stamp s)=true) s3_24 := by decide +kernel
theorem filter3_25 : (fun s => paired s → tree4.has s (stamp s)=true) s3_25 := by decide +kernel
theorem filter3_26 : (fun s => paired s → tree4.has s (stamp s)=true) s3_26 := by decide +kernel
theorem filter3_27 : (fun s => paired s → tree4.has s (stamp s)=true) s3_27 := by decide +kernel
theorem filter3_28 : (fun s => paired s → tree4.has s (stamp s)=true) s3_28 := by decide +kernel
theorem filter3_29 : (fun s => paired s → tree4.has s (stamp s)=true) s3_29 := by decide +kernel
theorem filter3_30 : (fun s => paired s → tree4.has s (stamp s)=true) s3_30 := by decide +kernel
theorem filter3_31 : (fun s => paired s → tree4.has s (stamp s)=true) s3_31 := by decide +kernel
theorem filter3_32 : (fun s => paired s → tree4.has s (stamp s)=true) s3_32 := by decide +kernel
theorem filter3_33 : (fun s => paired s → tree4.has s (stamp s)=true) s3_33 := by decide +kernel
theorem filter3_34 : (fun s => paired s → tree4.has s (stamp s)=true) s3_34 := by decide +kernel
theorem filter3_35 : (fun s => paired s → tree4.has s (stamp s)=true) s3_35 := by decide +kernel
theorem filter3_36 : (fun s => paired s → tree4.has s (stamp s)=true) s3_36 := by decide +kernel
theorem filter3_37 : (fun s => paired s → tree4.has s (stamp s)=true) s3_37 := by decide +kernel
theorem filter3_38 : (fun s => paired s → tree4.has s (stamp s)=true) s3_38 := by decide +kernel
theorem filter3_39 : (fun s => paired s → tree4.has s (stamp s)=true) s3_39 := by decide +kernel
theorem filter3_40 : (fun s => paired s → tree4.has s (stamp s)=true) s3_40 := by decide +kernel
theorem filter3_41 : (fun s => paired s → tree4.has s (stamp s)=true) s3_41 := by decide +kernel
theorem filter3_42 : (fun s => paired s → tree4.has s (stamp s)=true) s3_42 := by decide +kernel
theorem filter3_43 : (fun s => paired s → tree4.has s (stamp s)=true) s3_43 := by decide +kernel
theorem filter3_44 : (fun s => paired s → tree4.has s (stamp s)=true) s3_44 := by decide +kernel
theorem filter3_45 : (fun s => paired s → tree4.has s (stamp s)=true) s3_45 := by decide +kernel
theorem filter3_46 : (fun s => paired s → tree4.has s (stamp s)=true) s3_46 := by decide +kernel
theorem filter3_47 : (fun s => paired s → tree4.has s (stamp s)=true) s3_47 := by decide +kernel
theorem filter3_48 : (fun s => paired s → tree4.has s (stamp s)=true) s3_48 := by decide +kernel
theorem filter3_49 : (fun s => paired s → tree4.has s (stamp s)=true) s3_49 := by decide +kernel
theorem filter3_50 : (fun s => paired s → tree4.has s (stamp s)=true) s3_50 := by decide +kernel
theorem filter3_51 : (fun s => paired s → tree4.has s (stamp s)=true) s3_51 := by decide +kernel
theorem filter3_52 : (fun s => paired s → tree4.has s (stamp s)=true) s3_52 := by decide +kernel
theorem filter3_53 : (fun s => paired s → tree4.has s (stamp s)=true) s3_53 := by decide +kernel
theorem filter3_54 : (fun s => paired s → tree4.has s (stamp s)=true) s3_54 := by decide +kernel
theorem filter3_55 : (fun s => paired s → tree4.has s (stamp s)=true) s3_55 := by decide +kernel
theorem filter3_56 : (fun s => paired s → tree4.has s (stamp s)=true) s3_56 := by decide +kernel
theorem filter3_57 : (fun s => paired s → tree4.has s (stamp s)=true) s3_57 := by decide +kernel
theorem filter3_58 : (fun s => paired s → tree4.has s (stamp s)=true) s3_58 := by decide +kernel
theorem filter3_59 : (fun s => paired s → tree4.has s (stamp s)=true) s3_59 := by decide +kernel
theorem filter3_60 : (fun s => paired s → tree4.has s (stamp s)=true) s3_60 := by decide +kernel
theorem filter3_61 : (fun s => paired s → tree4.has s (stamp s)=true) s3_61 := by decide +kernel
theorem filter3_62 : (fun s => paired s → tree4.has s (stamp s)=true) s3_62 := by decide +kernel
theorem filter3_63 : (fun s => paired s → tree4.has s (stamp s)=true) s3_63 := by decide +kernel
theorem filter3_64 : (fun s => paired s → tree4.has s (stamp s)=true) s3_64 := by decide +kernel
theorem filter3_65 : (fun s => paired s → tree4.has s (stamp s)=true) s3_65 := by decide +kernel
theorem filter3_66 : (fun s => paired s → tree4.has s (stamp s)=true) s3_66 := by decide +kernel
theorem filter3_67 : (fun s => paired s → tree4.has s (stamp s)=true) s3_67 := by decide +kernel
theorem filter3_68 : (fun s => paired s → tree4.has s (stamp s)=true) s3_68 := by decide +kernel
theorem filter3_69 : (fun s => paired s → tree4.has s (stamp s)=true) s3_69 := by decide +kernel
theorem filter3_70 : (fun s => paired s → tree4.has s (stamp s)=true) s3_70 := by decide +kernel
theorem filter3_71 : (fun s => paired s → tree4.has s (stamp s)=true) s3_71 := by decide +kernel
theorem filter3_72 : (fun s => paired s → tree4.has s (stamp s)=true) s3_72 := by decide +kernel
theorem filter3_73 : (fun s => paired s → tree4.has s (stamp s)=true) s3_73 := by decide +kernel
theorem filter3_74 : (fun s => paired s → tree4.has s (stamp s)=true) s3_74 := by decide +kernel
theorem filter3_75 : (fun s => paired s → tree4.has s (stamp s)=true) s3_75 := by decide +kernel
theorem filter3_76 : (fun s => paired s → tree4.has s (stamp s)=true) s3_76 := by decide +kernel
theorem filter3_77 : (fun s => paired s → tree4.has s (stamp s)=true) s3_77 := by decide +kernel
theorem filter3_78 : (fun s => paired s → tree4.has s (stamp s)=true) s3_78 := by decide +kernel
theorem filter3_79 : (fun s => paired s → tree4.has s (stamp s)=true) s3_79 := by decide +kernel
theorem filter3_80 : (fun s => paired s → tree4.has s (stamp s)=true) s3_80 := by decide +kernel
theorem filter3_81 : (fun s => paired s → tree4.has s (stamp s)=true) s3_81 := by decide +kernel
theorem filter3_82 : (fun s => paired s → tree4.has s (stamp s)=true) s3_82 := by decide +kernel
theorem filter3_83 : (fun s => paired s → tree4.has s (stamp s)=true) s3_83 := by decide +kernel
theorem filter3_84 : (fun s => paired s → tree4.has s (stamp s)=true) s3_84 := by decide +kernel
theorem filter3_85 : (fun s => paired s → tree4.has s (stamp s)=true) s3_85 := by decide +kernel
theorem filter3_86 : (fun s => paired s → tree4.has s (stamp s)=true) s3_86 := by decide +kernel
theorem filter3_87 : (fun s => paired s → tree4.has s (stamp s)=true) s3_87 := by decide +kernel
theorem filter3_88 : (fun s => paired s → tree4.has s (stamp s)=true) s3_88 := by decide +kernel
theorem filter3_89 : (fun s => paired s → tree4.has s (stamp s)=true) s3_89 := by decide +kernel
theorem filter3_90 : (fun s => paired s → tree4.has s (stamp s)=true) s3_90 := by decide +kernel
theorem filter3_91 : (fun s => paired s → tree4.has s (stamp s)=true) s3_91 := by decide +kernel
theorem filter3_92 : (fun s => paired s → tree4.has s (stamp s)=true) s3_92 := by decide +kernel
theorem filter3_93 : (fun s => paired s → tree4.has s (stamp s)=true) s3_93 := by decide +kernel
theorem filter3_94 : (fun s => paired s → tree4.has s (stamp s)=true) s3_94 := by decide +kernel
theorem filter3_95 : (fun s => paired s → tree4.has s (stamp s)=true) s3_95 := by decide +kernel
theorem filter3_96 : (fun s => paired s → tree4.has s (stamp s)=true) s3_96 := by decide +kernel
theorem filter3_97 : (fun s => paired s → tree4.has s (stamp s)=true) s3_97 := by decide +kernel
theorem filter3_98 : (fun s => paired s → tree4.has s (stamp s)=true) s3_98 := by decide +kernel
theorem filter3_99 : (fun s => paired s → tree4.has s (stamp s)=true) s3_99 := by decide +kernel
theorem filter3_100 : (fun s => paired s → tree4.has s (stamp s)=true) s3_100 := by decide +kernel
theorem filter3_101 : (fun s => paired s → tree4.has s (stamp s)=true) s3_101 := by decide +kernel
theorem filter3_102 : (fun s => paired s → tree4.has s (stamp s)=true) s3_102 := by decide +kernel
theorem filter3_103 : (fun s => paired s → tree4.has s (stamp s)=true) s3_103 := by decide +kernel
theorem filter3_104 : (fun s => paired s → tree4.has s (stamp s)=true) s3_104 := by decide +kernel
theorem filter3_105 : (fun s => paired s → tree4.has s (stamp s)=true) s3_105 := by decide +kernel
theorem filter3_106 : (fun s => paired s → tree4.has s (stamp s)=true) s3_106 := by decide +kernel
theorem filter3_107 : (fun s => paired s → tree4.has s (stamp s)=true) s3_107 := by decide +kernel
theorem filter3_108 : (fun s => paired s → tree4.has s (stamp s)=true) s3_108 := by decide +kernel
theorem filter3_109 : (fun s => paired s → tree4.has s (stamp s)=true) s3_109 := by decide +kernel
theorem filter3_110 : (fun s => paired s → tree4.has s (stamp s)=true) s3_110 := by decide +kernel
theorem filter3_111 : (fun s => paired s → tree4.has s (stamp s)=true) s3_111 := by decide +kernel
theorem filter3_112 : (fun s => paired s → tree4.has s (stamp s)=true) s3_112 := by decide +kernel
theorem filter3_113 : (fun s => paired s → tree4.has s (stamp s)=true) s3_113 := by decide +kernel
theorem filter3_114 : (fun s => paired s → tree4.has s (stamp s)=true) s3_114 := by decide +kernel
theorem filter3_115 : (fun s => paired s → tree4.has s (stamp s)=true) s3_115 := by decide +kernel
theorem filter3_116 : (fun s => paired s → tree4.has s (stamp s)=true) s3_116 := by decide +kernel
theorem filter3_117 : (fun s => paired s → tree4.has s (stamp s)=true) s3_117 := by decide +kernel
theorem filter3_118 : (fun s => paired s → tree4.has s (stamp s)=true) s3_118 := by decide +kernel
theorem filter3_119 : (fun s => paired s → tree4.has s (stamp s)=true) s3_119 := by decide +kernel
theorem filter3_120 : (fun s => paired s → tree4.has s (stamp s)=true) s3_120 := by decide +kernel
theorem filter3_121 : (fun s => paired s → tree4.has s (stamp s)=true) s3_121 := by decide +kernel
theorem filter3_122 : (fun s => paired s → tree4.has s (stamp s)=true) s3_122 := by decide +kernel
theorem filter3_123 : (fun s => paired s → tree4.has s (stamp s)=true) s3_123 := by decide +kernel
theorem filter3_124 : (fun s => paired s → tree4.has s (stamp s)=true) s3_124 := by decide +kernel
theorem filter3_125 : (fun s => paired s → tree4.has s (stamp s)=true) s3_125 := by decide +kernel
theorem filter3_126 : (fun s => paired s → tree4.has s (stamp s)=true) s3_126 := by decide +kernel
theorem filter3_127 : (fun s => paired s → tree4.has s (stamp s)=true) s3_127 := by decide +kernel
theorem filter3_128 : (fun s => paired s → tree4.has s (stamp s)=true) s3_128 := by decide +kernel
theorem filter3_129 : (fun s => paired s → tree4.has s (stamp s)=true) s3_129 := by decide +kernel
theorem filter3_130 : (fun s => paired s → tree4.has s (stamp s)=true) s3_130 := by decide +kernel
theorem filter3_131 : (fun s => paired s → tree4.has s (stamp s)=true) s3_131 := by decide +kernel
theorem filter3_132 : (fun s => paired s → tree4.has s (stamp s)=true) s3_132 := by decide +kernel
theorem filter3_133 : (fun s => paired s → tree4.has s (stamp s)=true) s3_133 := by decide +kernel
theorem filter3_134 : (fun s => paired s → tree4.has s (stamp s)=true) s3_134 := by decide +kernel
theorem filter3_135 : (fun s => paired s → tree4.has s (stamp s)=true) s3_135 := by decide +kernel
theorem filter3_136 : (fun s => paired s → tree4.has s (stamp s)=true) s3_136 := by decide +kernel
theorem filter3_137 : (fun s => paired s → tree4.has s (stamp s)=true) s3_137 := by decide +kernel
theorem filter3_138 : (fun s => paired s → tree4.has s (stamp s)=true) s3_138 := by decide +kernel
theorem filter3_139 : (fun s => paired s → tree4.has s (stamp s)=true) s3_139 := by decide +kernel
theorem filter3_140 : (fun s => paired s → tree4.has s (stamp s)=true) s3_140 := by decide +kernel
theorem filter3_141 : (fun s => paired s → tree4.has s (stamp s)=true) s3_141 := by decide +kernel
theorem filter3_142 : (fun s => paired s → tree4.has s (stamp s)=true) s3_142 := by decide +kernel
theorem filter3_143 : (fun s => paired s → tree4.has s (stamp s)=true) s3_143 := by decide +kernel
theorem filter3_144 : (fun s => paired s → tree4.has s (stamp s)=true) s3_144 := by decide +kernel
theorem filter3_145 : (fun s => paired s → tree4.has s (stamp s)=true) s3_145 := by decide +kernel
theorem filter3_146 : (fun s => paired s → tree4.has s (stamp s)=true) s3_146 := by decide +kernel
theorem filter3_147 : (fun s => paired s → tree4.has s (stamp s)=true) s3_147 := by decide +kernel
theorem filter3_148 : (fun s => paired s → tree4.has s (stamp s)=true) s3_148 := by decide +kernel
theorem filter3_149 : (fun s => paired s → tree4.has s (stamp s)=true) s3_149 := by decide +kernel
theorem filter3_150 : (fun s => paired s → tree4.has s (stamp s)=true) s3_150 := by decide +kernel
theorem filter3_151 : (fun s => paired s → tree4.has s (stamp s)=true) s3_151 := by decide +kernel
theorem filter3_152 : (fun s => paired s → tree4.has s (stamp s)=true) s3_152 := by decide +kernel
theorem filter3_153 : (fun s => paired s → tree4.has s (stamp s)=true) s3_153 := by decide +kernel
theorem filter3_154 : (fun s => paired s → tree4.has s (stamp s)=true) s3_154 := by decide +kernel
theorem filter3_155 : (fun s => paired s → tree4.has s (stamp s)=true) s3_155 := by decide +kernel
theorem filter3_156 : (fun s => paired s → tree4.has s (stamp s)=true) s3_156 := by decide +kernel
theorem filter3_157 : (fun s => paired s → tree4.has s (stamp s)=true) s3_157 := by decide +kernel
theorem filter3_158 : (fun s => paired s → tree4.has s (stamp s)=true) s3_158 := by decide +kernel
theorem filter3_159 : (fun s => paired s → tree4.has s (stamp s)=true) s3_159 := by decide +kernel
theorem filter3_160 : (fun s => paired s → tree4.has s (stamp s)=true) s3_160 := by decide +kernel
theorem filter3_161 : (fun s => paired s → tree4.has s (stamp s)=true) s3_161 := by decide +kernel
theorem filter3_162 : (fun s => paired s → tree4.has s (stamp s)=true) s3_162 := by decide +kernel
theorem filter3_163 : (fun s => paired s → tree4.has s (stamp s)=true) s3_163 := by decide +kernel
theorem filter3_164 : (fun s => paired s → tree4.has s (stamp s)=true) s3_164 := by decide +kernel
theorem filter3_165 : (fun s => paired s → tree4.has s (stamp s)=true) s3_165 := by decide +kernel
theorem filter3_166 : (fun s => paired s → tree4.has s (stamp s)=true) s3_166 := by decide +kernel
theorem filter3_167 : (fun s => paired s → tree4.has s (stamp s)=true) s3_167 := by decide +kernel
theorem filter3_168 : (fun s => paired s → tree4.has s (stamp s)=true) s3_168 := by decide +kernel
theorem filter3_169 : (fun s => paired s → tree4.has s (stamp s)=true) s3_169 := by decide +kernel
theorem filter3_170 : (fun s => paired s → tree4.has s (stamp s)=true) s3_170 := by decide +kernel
theorem filter3_171 : (fun s => paired s → tree4.has s (stamp s)=true) s3_171 := by decide +kernel
theorem filter3_172 : (fun s => paired s → tree4.has s (stamp s)=true) s3_172 := by decide +kernel
theorem filter3_173 : (fun s => paired s → tree4.has s (stamp s)=true) s3_173 := by decide +kernel
theorem filter3_174 : (fun s => paired s → tree4.has s (stamp s)=true) s3_174 := by decide +kernel
theorem filter3_175 : (fun s => paired s → tree4.has s (stamp s)=true) s3_175 := by decide +kernel
theorem filter3_176 : (fun s => paired s → tree4.has s (stamp s)=true) s3_176 := by decide +kernel
theorem filter3_177 : (fun s => paired s → tree4.has s (stamp s)=true) s3_177 := by decide +kernel
theorem filter3_178 : (fun s => paired s → tree4.has s (stamp s)=true) s3_178 := by decide +kernel
theorem filter3_179 : (fun s => paired s → tree4.has s (stamp s)=true) s3_179 := by decide +kernel
theorem filter3_180 : (fun s => paired s → tree4.has s (stamp s)=true) s3_180 := by decide +kernel
theorem filter3_181 : (fun s => paired s → tree4.has s (stamp s)=true) s3_181 := by decide +kernel
theorem filter3_182 : (fun s => paired s → tree4.has s (stamp s)=true) s3_182 := by decide +kernel
theorem filter3_183 : (fun s => paired s → tree4.has s (stamp s)=true) s3_183 := by decide +kernel
theorem filter3_184 : (fun s => paired s → tree4.has s (stamp s)=true) s3_184 := by decide +kernel
theorem filter3_185 : (fun s => paired s → tree4.has s (stamp s)=true) s3_185 := by decide +kernel
theorem filter3_186 : (fun s => paired s → tree4.has s (stamp s)=true) s3_186 := by decide +kernel
theorem filter3_187 : (fun s => paired s → tree4.has s (stamp s)=true) s3_187 := by decide +kernel
theorem filter3_188 : (fun s => paired s → tree4.has s (stamp s)=true) s3_188 := by decide +kernel
theorem filter3_189 : (fun s => paired s → tree4.has s (stamp s)=true) s3_189 := by decide +kernel
theorem filter3_190 : (fun s => paired s → tree4.has s (stamp s)=true) s3_190 := by decide +kernel
theorem filter3_191 : (fun s => paired s → tree4.has s (stamp s)=true) s3_191 := by decide +kernel
theorem filter3_192 : (fun s => paired s → tree4.has s (stamp s)=true) s3_192 := by decide +kernel
theorem filter3_193 : (fun s => paired s → tree4.has s (stamp s)=true) s3_193 := by decide +kernel
theorem filter3_194 : (fun s => paired s → tree4.has s (stamp s)=true) s3_194 := by decide +kernel
theorem filter3_195 : (fun s => paired s → tree4.has s (stamp s)=true) s3_195 := by decide +kernel
theorem filter3_196 : (fun s => paired s → tree4.has s (stamp s)=true) s3_196 := by decide +kernel
theorem filter3_197 : (fun s => paired s → tree4.has s (stamp s)=true) s3_197 := by decide +kernel
theorem filter3_198 : (fun s => paired s → tree4.has s (stamp s)=true) s3_198 := by decide +kernel
theorem filter3_199 : (fun s => paired s → tree4.has s (stamp s)=true) s3_199 := by decide +kernel
theorem filter3_200 : (fun s => paired s → tree4.has s (stamp s)=true) s3_200 := by decide +kernel
theorem filter3_201 : (fun s => paired s → tree4.has s (stamp s)=true) s3_201 := by decide +kernel
theorem filter3_202 : (fun s => paired s → tree4.has s (stamp s)=true) s3_202 := by decide +kernel
theorem filter3_203 : (fun s => paired s → tree4.has s (stamp s)=true) s3_203 := by decide +kernel
theorem filter3_204 : (fun s => paired s → tree4.has s (stamp s)=true) s3_204 := by decide +kernel
theorem filter3_205 : (fun s => paired s → tree4.has s (stamp s)=true) s3_205 := by decide +kernel
theorem filter3_206 : (fun s => paired s → tree4.has s (stamp s)=true) s3_206 := by decide +kernel
theorem filter3_207 : (fun s => paired s → tree4.has s (stamp s)=true) s3_207 := by decide +kernel
theorem filter3_208 : (fun s => paired s → tree4.has s (stamp s)=true) s3_208 := by decide +kernel
theorem filter3_209 : (fun s => paired s → tree4.has s (stamp s)=true) s3_209 := by decide +kernel
theorem filter3_210 : (fun s => paired s → tree4.has s (stamp s)=true) s3_210 := by decide +kernel
theorem filter3_211 : (fun s => paired s → tree4.has s (stamp s)=true) s3_211 := by decide +kernel
theorem filter3_212 : (fun s => paired s → tree4.has s (stamp s)=true) s3_212 := by decide +kernel
theorem filter3_213 : (fun s => paired s → tree4.has s (stamp s)=true) s3_213 := by decide +kernel
theorem filter3_214 : (fun s => paired s → tree4.has s (stamp s)=true) s3_214 := by decide +kernel
theorem filter3_215 : (fun s => paired s → tree4.has s (stamp s)=true) s3_215 := by decide +kernel
theorem filter3_216 : (fun s => paired s → tree4.has s (stamp s)=true) s3_216 := by decide +kernel
theorem filter3_217 : (fun s => paired s → tree4.has s (stamp s)=true) s3_217 := by decide +kernel
theorem filter3_218 : (fun s => paired s → tree4.has s (stamp s)=true) s3_218 := by decide +kernel
theorem filter3_219 : (fun s => paired s → tree4.has s (stamp s)=true) s3_219 := by decide +kernel
theorem filter3_220 : (fun s => paired s → tree4.has s (stamp s)=true) s3_220 := by decide +kernel
theorem filter3_221 : (fun s => paired s → tree4.has s (stamp s)=true) s3_221 := by decide +kernel
theorem filter3_222 : (fun s => paired s → tree4.has s (stamp s)=true) s3_222 := by decide +kernel
theorem filter3_223 : (fun s => paired s → tree4.has s (stamp s)=true) s3_223 := by decide +kernel
theorem filter3_224 : (fun s => paired s → tree4.has s (stamp s)=true) s3_224 := by decide +kernel
theorem filter3_225 : (fun s => paired s → tree4.has s (stamp s)=true) s3_225 := by decide +kernel
theorem filter3_226 : (fun s => paired s → tree4.has s (stamp s)=true) s3_226 := by decide +kernel
theorem filter3_227 : (fun s => paired s → tree4.has s (stamp s)=true) s3_227 := by decide +kernel
theorem filter3_228 : (fun s => paired s → tree4.has s (stamp s)=true) s3_228 := by decide +kernel
theorem filter3_229 : (fun s => paired s → tree4.has s (stamp s)=true) s3_229 := by decide +kernel
theorem filter3_230 : (fun s => paired s → tree4.has s (stamp s)=true) s3_230 := by decide +kernel
theorem filter3_231 : (fun s => paired s → tree4.has s (stamp s)=true) s3_231 := by decide +kernel
theorem filter3_232 : (fun s => paired s → tree4.has s (stamp s)=true) s3_232 := by decide +kernel
theorem filter3_233 : (fun s => paired s → tree4.has s (stamp s)=true) s3_233 := by decide +kernel
theorem filter3_234 : (fun s => paired s → tree4.has s (stamp s)=true) s3_234 := by decide +kernel
theorem filter3_235 : (fun s => paired s → tree4.has s (stamp s)=true) s3_235 := by decide +kernel
theorem filter3_236 : (fun s => paired s → tree4.has s (stamp s)=true) s3_236 := by decide +kernel
theorem filter3_237 : (fun s => paired s → tree4.has s (stamp s)=true) s3_237 := by decide +kernel
theorem filter3_238 : (fun s => paired s → tree4.has s (stamp s)=true) s3_238 := by decide +kernel
theorem filter3_239 : (fun s => paired s → tree4.has s (stamp s)=true) s3_239 := by decide +kernel
theorem filter3_240 : (fun s => paired s → tree4.has s (stamp s)=true) s3_240 := by decide +kernel
theorem filter3_241 : (fun s => paired s → tree4.has s (stamp s)=true) s3_241 := by decide +kernel
theorem filter3_242 : (fun s => paired s → tree4.has s (stamp s)=true) s3_242 := by decide +kernel
theorem filter3_243 : (fun s => paired s → tree4.has s (stamp s)=true) s3_243 := by decide +kernel
theorem filter3_244 : (fun s => paired s → tree4.has s (stamp s)=true) s3_244 := by decide +kernel
theorem filter3_245 : (fun s => paired s → tree4.has s (stamp s)=true) s3_245 := by decide +kernel
theorem filter3_246 : (fun s => paired s → tree4.has s (stamp s)=true) s3_246 := by decide +kernel
theorem filter3_247 : (fun s => paired s → tree4.has s (stamp s)=true) s3_247 := by decide +kernel
theorem filter3_248 : (fun s => paired s → tree4.has s (stamp s)=true) s3_248 := by decide +kernel
theorem filter3_249 : (fun s => paired s → tree4.has s (stamp s)=true) s3_249 := by decide +kernel
theorem filter3_250 : (fun s => paired s → tree4.has s (stamp s)=true) s3_250 := by decide +kernel
theorem filter3_251 : (fun s => paired s → tree4.has s (stamp s)=true) s3_251 := by decide +kernel
theorem filter3_252 : (fun s => paired s → tree4.has s (stamp s)=true) s3_252 := by decide +kernel
theorem filter3_253 : (fun s => paired s → tree4.has s (stamp s)=true) s3_253 := by decide +kernel
theorem filter3_254 : (fun s => paired s → tree4.has s (stamp s)=true) s3_254 := by decide +kernel
theorem filter3_255 : (fun s => paired s → tree4.has s (stamp s)=true) s3_255 := by decide +kernel
theorem filter3_256 : (fun s => paired s → tree4.has s (stamp s)=true) s3_256 := by decide +kernel
theorem filter3_257 : (fun s => paired s → tree4.has s (stamp s)=true) s3_257 := by decide +kernel
theorem filter3_258 : (fun s => paired s → tree4.has s (stamp s)=true) s3_258 := by decide +kernel
theorem filter3_259 : (fun s => paired s → tree4.has s (stamp s)=true) s3_259 := by decide +kernel
theorem filter3_260 : (fun s => paired s → tree4.has s (stamp s)=true) s3_260 := by decide +kernel
theorem filter3_261 : (fun s => paired s → tree4.has s (stamp s)=true) s3_261 := by decide +kernel
theorem filter3_262 : (fun s => paired s → tree4.has s (stamp s)=true) s3_262 := by decide +kernel
theorem filter3_263 : (fun s => paired s → tree4.has s (stamp s)=true) s3_263 := by decide +kernel
theorem filter3_264 : (fun s => paired s → tree4.has s (stamp s)=true) s3_264 := by decide +kernel
theorem filter3_265 : (fun s => paired s → tree4.has s (stamp s)=true) s3_265 := by decide +kernel
theorem filter3_266 : (fun s => paired s → tree4.has s (stamp s)=true) s3_266 := by decide +kernel
theorem filter3_267 : (fun s => paired s → tree4.has s (stamp s)=true) s3_267 := by decide +kernel
theorem filter3_268 : (fun s => paired s → tree4.has s (stamp s)=true) s3_268 := by decide +kernel
theorem filter3_269 : (fun s => paired s → tree4.has s (stamp s)=true) s3_269 := by decide +kernel
theorem filter3_270 : (fun s => paired s → tree4.has s (stamp s)=true) s3_270 := by decide +kernel
theorem filter3_271 : (fun s => paired s → tree4.has s (stamp s)=true) s3_271 := by decide +kernel
theorem filter3_272 : (fun s => paired s → tree4.has s (stamp s)=true) s3_272 := by decide +kernel
theorem filter3_273 : (fun s => paired s → tree4.has s (stamp s)=true) s3_273 := by decide +kernel
theorem filter3_274 : (fun s => paired s → tree4.has s (stamp s)=true) s3_274 := by decide +kernel
theorem filter3_275 : (fun s => paired s → tree4.has s (stamp s)=true) s3_275 := by decide +kernel
theorem filter3_276 : (fun s => paired s → tree4.has s (stamp s)=true) s3_276 := by decide +kernel
theorem filter3_277 : (fun s => paired s → tree4.has s (stamp s)=true) s3_277 := by decide +kernel
theorem filter3_278 : (fun s => paired s → tree4.has s (stamp s)=true) s3_278 := by decide +kernel
theorem filter3_279 : (fun s => paired s → tree4.has s (stamp s)=true) s3_279 := by decide +kernel
theorem filter3_280 : (fun s => paired s → tree4.has s (stamp s)=true) s3_280 := by decide +kernel
theorem filter3_281 : (fun s => paired s → tree4.has s (stamp s)=true) s3_281 := by decide +kernel
theorem filter3_282 : (fun s => paired s → tree4.has s (stamp s)=true) s3_282 := by decide +kernel
theorem filter3_283 : (fun s => paired s → tree4.has s (stamp s)=true) s3_283 := by decide +kernel
theorem filter3_284 : (fun s => paired s → tree4.has s (stamp s)=true) s3_284 := by decide +kernel
theorem filter3_285 : (fun s => paired s → tree4.has s (stamp s)=true) s3_285 := by decide +kernel
theorem filter3_286 : (fun s => paired s → tree4.has s (stamp s)=true) s3_286 := by decide +kernel
theorem filter3_287 : (fun s => paired s → tree4.has s (stamp s)=true) s3_287 := by decide +kernel
theorem filter3_288 : (fun s => paired s → tree4.has s (stamp s)=true) s3_288 := by decide +kernel
theorem filter3_289 : (fun s => paired s → tree4.has s (stamp s)=true) s3_289 := by decide +kernel
theorem filter3_290 : (fun s => paired s → tree4.has s (stamp s)=true) s3_290 := by decide +kernel
theorem filter3_291 : (fun s => paired s → tree4.has s (stamp s)=true) s3_291 := by decide +kernel
theorem filter3_292 : (fun s => paired s → tree4.has s (stamp s)=true) s3_292 := by decide +kernel
theorem filter3_293 : (fun s => paired s → tree4.has s (stamp s)=true) s3_293 := by decide +kernel
theorem filter3_294 : (fun s => paired s → tree4.has s (stamp s)=true) s3_294 := by decide +kernel
theorem filter3_295 : (fun s => paired s → tree4.has s (stamp s)=true) s3_295 := by decide +kernel
theorem filter3_296 : (fun s => paired s → tree4.has s (stamp s)=true) s3_296 := by decide +kernel
theorem filter3_297 : (fun s => paired s → tree4.has s (stamp s)=true) s3_297 := by decide +kernel
theorem filter3_298 : (fun s => paired s → tree4.has s (stamp s)=true) s3_298 := by decide +kernel
theorem filter3_299 : (fun s => paired s → tree4.has s (stamp s)=true) s3_299 := by decide +kernel
theorem filter3_300 : (fun s => paired s → tree4.has s (stamp s)=true) s3_300 := by decide +kernel
theorem filter3_301 : (fun s => paired s → tree4.has s (stamp s)=true) s3_301 := by decide +kernel
theorem filter3_302 : (fun s => paired s → tree4.has s (stamp s)=true) s3_302 := by decide +kernel
theorem filter3_303 : (fun s => paired s → tree4.has s (stamp s)=true) s3_303 := by decide +kernel
theorem filter3_304 : (fun s => paired s → tree4.has s (stamp s)=true) s3_304 := by decide +kernel
theorem filter3_305 : (fun s => paired s → tree4.has s (stamp s)=true) s3_305 := by decide +kernel
theorem filter3_306 : (fun s => paired s → tree4.has s (stamp s)=true) s3_306 := by decide +kernel
theorem filter3_307 : (fun s => paired s → tree4.has s (stamp s)=true) s3_307 := by decide +kernel
theorem filter3_308 : (fun s => paired s → tree4.has s (stamp s)=true) s3_308 := by decide +kernel
theorem filter3_309 : (fun s => paired s → tree4.has s (stamp s)=true) s3_309 := by decide +kernel
theorem filter3_310 : (fun s => paired s → tree4.has s (stamp s)=true) s3_310 := by decide +kernel
theorem filter3_311 : (fun s => paired s → tree4.has s (stamp s)=true) s3_311 := by decide +kernel
theorem filter3_312 : (fun s => paired s → tree4.has s (stamp s)=true) s3_312 := by decide +kernel
theorem filter3_313 : (fun s => paired s → tree4.has s (stamp s)=true) s3_313 := by decide +kernel
theorem filter3_314 : (fun s => paired s → tree4.has s (stamp s)=true) s3_314 := by decide +kernel
theorem filter3_315 : (fun s => paired s → tree4.has s (stamp s)=true) s3_315 := by decide +kernel
theorem filter3_316 : (fun s => paired s → tree4.has s (stamp s)=true) s3_316 := by decide +kernel
theorem filter3_317 : (fun s => paired s → tree4.has s (stamp s)=true) s3_317 := by decide +kernel
theorem filter3_318 : (fun s => paired s → tree4.has s (stamp s)=true) s3_318 := by decide +kernel
theorem filter3_319 : (fun s => paired s → tree4.has s (stamp s)=true) s3_319 := by decide +kernel
theorem filter3_320 : (fun s => paired s → tree4.has s (stamp s)=true) s3_320 := by decide +kernel
theorem filter3_321 : (fun s => paired s → tree4.has s (stamp s)=true) s3_321 := by decide +kernel
theorem filter3_322 : (fun s => paired s → tree4.has s (stamp s)=true) s3_322 := by decide +kernel
theorem filter3_323 : (fun s => paired s → tree4.has s (stamp s)=true) s3_323 := by decide +kernel
theorem filter3_324 : (fun s => paired s → tree4.has s (stamp s)=true) s3_324 := by decide +kernel
theorem filter3_325 : (fun s => paired s → tree4.has s (stamp s)=true) s3_325 := by decide +kernel
theorem filter3_326 : (fun s => paired s → tree4.has s (stamp s)=true) s3_326 := by decide +kernel
theorem filter3_327 : (fun s => paired s → tree4.has s (stamp s)=true) s3_327 := by decide +kernel
theorem filter3_328 : (fun s => paired s → tree4.has s (stamp s)=true) s3_328 := by decide +kernel
theorem filter3_329 : (fun s => paired s → tree4.has s (stamp s)=true) s3_329 := by decide +kernel
theorem filter3_330 : (fun s => paired s → tree4.has s (stamp s)=true) s3_330 := by decide +kernel
theorem filter3_331 : (fun s => paired s → tree4.has s (stamp s)=true) s3_331 := by decide +kernel
theorem filter3_332 : (fun s => paired s → tree4.has s (stamp s)=true) s3_332 := by decide +kernel
theorem filter3_333 : (fun s => paired s → tree4.has s (stamp s)=true) s3_333 := by decide +kernel
theorem filter3_334 : (fun s => paired s → tree4.has s (stamp s)=true) s3_334 := by decide +kernel
theorem filter3_335 : (fun s => paired s → tree4.has s (stamp s)=true) s3_335 := by decide +kernel
theorem filter3_336 : (fun s => paired s → tree4.has s (stamp s)=true) s3_336 := by decide +kernel
theorem filter3_337 : (fun s => paired s → tree4.has s (stamp s)=true) s3_337 := by decide +kernel
theorem filter3_338 : (fun s => paired s → tree4.has s (stamp s)=true) s3_338 := by decide +kernel
theorem filter3_339 : (fun s => paired s → tree4.has s (stamp s)=true) s3_339 := by decide +kernel
theorem filter3_340 : (fun s => paired s → tree4.has s (stamp s)=true) s3_340 := by decide +kernel
theorem filter3_341 : (fun s => paired s → tree4.has s (stamp s)=true) s3_341 := by decide +kernel
theorem filter3_342 : (fun s => paired s → tree4.has s (stamp s)=true) s3_342 := by decide +kernel
theorem filter3_343 : (fun s => paired s → tree4.has s (stamp s)=true) s3_343 := by decide +kernel
theorem filter3_344 : (fun s => paired s → tree4.has s (stamp s)=true) s3_344 := by decide +kernel
theorem filter3_345 : (fun s => paired s → tree4.has s (stamp s)=true) s3_345 := by decide +kernel
theorem filter3_346 : (fun s => paired s → tree4.has s (stamp s)=true) s3_346 := by decide +kernel
theorem filter3_347 : (fun s => paired s → tree4.has s (stamp s)=true) s3_347 := by decide +kernel
theorem filter3_348 : (fun s => paired s → tree4.has s (stamp s)=true) s3_348 := by decide +kernel
theorem filter3_349 : (fun s => paired s → tree4.has s (stamp s)=true) s3_349 := by decide +kernel
theorem filter3_350 : (fun s => paired s → tree4.has s (stamp s)=true) s3_350 := by decide +kernel
theorem filter3_351 : (fun s => paired s → tree4.has s (stamp s)=true) s3_351 := by decide +kernel
theorem filter3_352 : (fun s => paired s → tree4.has s (stamp s)=true) s3_352 := by decide +kernel
theorem filter3_353 : (fun s => paired s → tree4.has s (stamp s)=true) s3_353 := by decide +kernel
theorem filter3_354 : (fun s => paired s → tree4.has s (stamp s)=true) s3_354 := by decide +kernel
theorem filter3_355 : (fun s => paired s → tree4.has s (stamp s)=true) s3_355 := by decide +kernel
theorem filter3_356 : (fun s => paired s → tree4.has s (stamp s)=true) s3_356 := by decide +kernel
theorem filter3_357 : (fun s => paired s → tree4.has s (stamp s)=true) s3_357 := by decide +kernel
theorem filter3_358 : (fun s => paired s → tree4.has s (stamp s)=true) s3_358 := by decide +kernel
theorem filter3_359 : (fun s => paired s → tree4.has s (stamp s)=true) s3_359 := by decide +kernel
theorem filter3_360 : (fun s => paired s → tree4.has s (stamp s)=true) s3_360 := by decide +kernel
theorem filter3_361 : (fun s => paired s → tree4.has s (stamp s)=true) s3_361 := by decide +kernel
theorem filter3_362 : (fun s => paired s → tree4.has s (stamp s)=true) s3_362 := by decide +kernel
theorem filter3_363 : (fun s => paired s → tree4.has s (stamp s)=true) s3_363 := by decide +kernel
theorem filter3_364 : (fun s => paired s → tree4.has s (stamp s)=true) s3_364 := by decide +kernel
theorem filter3_365 : (fun s => paired s → tree4.has s (stamp s)=true) s3_365 := by decide +kernel
theorem filter3_366 : (fun s => paired s → tree4.has s (stamp s)=true) s3_366 := by decide +kernel
theorem filter3_367 : (fun s => paired s → tree4.has s (stamp s)=true) s3_367 := by decide +kernel
theorem filter3_368 : (fun s => paired s → tree4.has s (stamp s)=true) s3_368 := by decide +kernel
theorem filter3_369 : (fun s => paired s → tree4.has s (stamp s)=true) s3_369 := by decide +kernel
theorem filter3_370 : (fun s => paired s → tree4.has s (stamp s)=true) s3_370 := by decide +kernel
theorem filter3_371 : (fun s => paired s → tree4.has s (stamp s)=true) s3_371 := by decide +kernel
theorem filter3_372 : (fun s => paired s → tree4.has s (stamp s)=true) s3_372 := by decide +kernel
theorem filter3_373 : (fun s => paired s → tree4.has s (stamp s)=true) s3_373 := by decide +kernel
theorem filter3_374 : (fun s => paired s → tree4.has s (stamp s)=true) s3_374 := by decide +kernel
theorem filter3_375 : (fun s => paired s → tree4.has s (stamp s)=true) s3_375 := by decide +kernel
theorem filter3_376 : (fun s => paired s → tree4.has s (stamp s)=true) s3_376 := by decide +kernel
theorem filter3_377 : (fun s => paired s → tree4.has s (stamp s)=true) s3_377 := by decide +kernel
theorem filter3_378 : (fun s => paired s → tree4.has s (stamp s)=true) s3_378 := by decide +kernel
theorem filter3_379 : (fun s => paired s → tree4.has s (stamp s)=true) s3_379 := by decide +kernel
theorem filter3_380 : (fun s => paired s → tree4.has s (stamp s)=true) s3_380 := by decide +kernel
theorem filter3_381 : (fun s => paired s → tree4.has s (stamp s)=true) s3_381 := by decide +kernel
theorem filter3_382 : (fun s => paired s → tree4.has s (stamp s)=true) s3_382 := by decide +kernel
theorem filter3_383 : (fun s => paired s → tree4.has s (stamp s)=true) s3_383 := by decide +kernel
theorem filter3_384 : (fun s => paired s → tree4.has s (stamp s)=true) s3_384 := by decide +kernel
theorem filter3_385 : (fun s => paired s → tree4.has s (stamp s)=true) s3_385 := by decide +kernel
theorem filter3_386 : (fun s => paired s → tree4.has s (stamp s)=true) s3_386 := by decide +kernel
theorem filter3_387 : (fun s => paired s → tree4.has s (stamp s)=true) s3_387 := by decide +kernel
theorem filter3_388 : (fun s => paired s → tree4.has s (stamp s)=true) s3_388 := by decide +kernel
theorem filter3_389 : (fun s => paired s → tree4.has s (stamp s)=true) s3_389 := by decide +kernel
theorem filter3_390 : (fun s => paired s → tree4.has s (stamp s)=true) s3_390 := by decide +kernel
theorem filterTree3_0 : ∀ s ∈ t3_0.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_0 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_2 : ∀ s ∈ t3_2.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_2 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_1 : ∀ s ∈ t3_1.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_1 filterTree3_0 filterTree3_2
theorem filterTree3_4 : ∀ s ∈ t3_4.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_4 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_5 : ∀ s ∈ t3_5.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_5 filterTree3_4 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_3 : ∀ s ∈ t3_3.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_3 filterTree3_1 filterTree3_5
theorem filterTree3_7 : ∀ s ∈ t3_7.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_7 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_8 : ∀ s ∈ t3_8.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_8 filterTree3_7 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_10 : ∀ s ∈ t3_10.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_10 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_11 : ∀ s ∈ t3_11.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_11 filterTree3_10 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_9 : ∀ s ∈ t3_9.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_9 filterTree3_8 filterTree3_11
theorem filterTree3_6 : ∀ s ∈ t3_6.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_6 filterTree3_3 filterTree3_9
theorem filterTree3_13 : ∀ s ∈ t3_13.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_13 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_14 : ∀ s ∈ t3_14.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_14 filterTree3_13 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_16 : ∀ s ∈ t3_16.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_16 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_17 : ∀ s ∈ t3_17.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_17 filterTree3_16 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_15 : ∀ s ∈ t3_15.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_15 filterTree3_14 filterTree3_17
theorem filterTree3_19 : ∀ s ∈ t3_19.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_19 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_20 : ∀ s ∈ t3_20.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_20 filterTree3_19 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_22 : ∀ s ∈ t3_22.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_22 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_23 : ∀ s ∈ t3_23.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_23 filterTree3_22 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_21 : ∀ s ∈ t3_21.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_21 filterTree3_20 filterTree3_23
theorem filterTree3_18 : ∀ s ∈ t3_18.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_18 filterTree3_15 filterTree3_21
theorem filterTree3_12 : ∀ s ∈ t3_12.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_12 filterTree3_6 filterTree3_18
theorem filterTree3_25 : ∀ s ∈ t3_25.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_25 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_26 : ∀ s ∈ t3_26.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_26 filterTree3_25 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_28 : ∀ s ∈ t3_28.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_28 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_29 : ∀ s ∈ t3_29.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_29 filterTree3_28 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_27 : ∀ s ∈ t3_27.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_27 filterTree3_26 filterTree3_29
theorem filterTree3_31 : ∀ s ∈ t3_31.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_31 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_32 : ∀ s ∈ t3_32.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_32 filterTree3_31 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_34 : ∀ s ∈ t3_34.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_34 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_35 : ∀ s ∈ t3_35.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_35 filterTree3_34 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_33 : ∀ s ∈ t3_33.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_33 filterTree3_32 filterTree3_35
theorem filterTree3_30 : ∀ s ∈ t3_30.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_30 filterTree3_27 filterTree3_33
theorem filterTree3_37 : ∀ s ∈ t3_37.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_37 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_38 : ∀ s ∈ t3_38.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_38 filterTree3_37 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_40 : ∀ s ∈ t3_40.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_40 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_41 : ∀ s ∈ t3_41.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_41 filterTree3_40 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_39 : ∀ s ∈ t3_39.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_39 filterTree3_38 filterTree3_41
theorem filterTree3_43 : ∀ s ∈ t3_43.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_43 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_44 : ∀ s ∈ t3_44.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_44 filterTree3_43 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_46 : ∀ s ∈ t3_46.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_46 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_47 : ∀ s ∈ t3_47.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_47 filterTree3_46 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_45 : ∀ s ∈ t3_45.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_45 filterTree3_44 filterTree3_47
theorem filterTree3_42 : ∀ s ∈ t3_42.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_42 filterTree3_39 filterTree3_45
theorem filterTree3_36 : ∀ s ∈ t3_36.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_36 filterTree3_30 filterTree3_42
theorem filterTree3_24 : ∀ s ∈ t3_24.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_24 filterTree3_12 filterTree3_36
theorem filterTree3_49 : ∀ s ∈ t3_49.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_49 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_51 : ∀ s ∈ t3_51.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_51 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_50 : ∀ s ∈ t3_50.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_50 filterTree3_49 filterTree3_51
theorem filterTree3_53 : ∀ s ∈ t3_53.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_53 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_54 : ∀ s ∈ t3_54.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_54 filterTree3_53 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_52 : ∀ s ∈ t3_52.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_52 filterTree3_50 filterTree3_54
theorem filterTree3_56 : ∀ s ∈ t3_56.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_56 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_57 : ∀ s ∈ t3_57.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_57 filterTree3_56 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_59 : ∀ s ∈ t3_59.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_59 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_60 : ∀ s ∈ t3_60.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_60 filterTree3_59 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_58 : ∀ s ∈ t3_58.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_58 filterTree3_57 filterTree3_60
theorem filterTree3_55 : ∀ s ∈ t3_55.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_55 filterTree3_52 filterTree3_58
theorem filterTree3_62 : ∀ s ∈ t3_62.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_62 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_63 : ∀ s ∈ t3_63.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_63 filterTree3_62 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_65 : ∀ s ∈ t3_65.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_65 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_66 : ∀ s ∈ t3_66.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_66 filterTree3_65 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_64 : ∀ s ∈ t3_64.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_64 filterTree3_63 filterTree3_66
theorem filterTree3_68 : ∀ s ∈ t3_68.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_68 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_69 : ∀ s ∈ t3_69.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_69 filterTree3_68 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_71 : ∀ s ∈ t3_71.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_71 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_72 : ∀ s ∈ t3_72.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_72 filterTree3_71 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_70 : ∀ s ∈ t3_70.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_70 filterTree3_69 filterTree3_72
theorem filterTree3_67 : ∀ s ∈ t3_67.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_67 filterTree3_64 filterTree3_70
theorem filterTree3_61 : ∀ s ∈ t3_61.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_61 filterTree3_55 filterTree3_67
theorem filterTree3_74 : ∀ s ∈ t3_74.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_74 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_75 : ∀ s ∈ t3_75.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_75 filterTree3_74 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_77 : ∀ s ∈ t3_77.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_77 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_78 : ∀ s ∈ t3_78.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_78 filterTree3_77 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_76 : ∀ s ∈ t3_76.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_76 filterTree3_75 filterTree3_78
theorem filterTree3_80 : ∀ s ∈ t3_80.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_80 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_81 : ∀ s ∈ t3_81.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_81 filterTree3_80 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_83 : ∀ s ∈ t3_83.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_83 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_84 : ∀ s ∈ t3_84.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_84 filterTree3_83 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_82 : ∀ s ∈ t3_82.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_82 filterTree3_81 filterTree3_84
theorem filterTree3_79 : ∀ s ∈ t3_79.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_79 filterTree3_76 filterTree3_82
theorem filterTree3_86 : ∀ s ∈ t3_86.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_86 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_87 : ∀ s ∈ t3_87.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_87 filterTree3_86 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_89 : ∀ s ∈ t3_89.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_89 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_90 : ∀ s ∈ t3_90.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_90 filterTree3_89 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_88 : ∀ s ∈ t3_88.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_88 filterTree3_87 filterTree3_90
theorem filterTree3_92 : ∀ s ∈ t3_92.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_92 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_93 : ∀ s ∈ t3_93.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_93 filterTree3_92 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_95 : ∀ s ∈ t3_95.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_95 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_96 : ∀ s ∈ t3_96.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_96 filterTree3_95 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_94 : ∀ s ∈ t3_94.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_94 filterTree3_93 filterTree3_96
theorem filterTree3_91 : ∀ s ∈ t3_91.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_91 filterTree3_88 filterTree3_94
theorem filterTree3_85 : ∀ s ∈ t3_85.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_85 filterTree3_79 filterTree3_91
theorem filterTree3_73 : ∀ s ∈ t3_73.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_73 filterTree3_61 filterTree3_85
theorem filterTree3_48 : ∀ s ∈ t3_48.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_48 filterTree3_24 filterTree3_73
theorem filterTree3_98 : ∀ s ∈ t3_98.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_98 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_100 : ∀ s ∈ t3_100.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_100 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_99 : ∀ s ∈ t3_99.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_99 filterTree3_98 filterTree3_100
theorem filterTree3_102 : ∀ s ∈ t3_102.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_102 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_103 : ∀ s ∈ t3_103.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_103 filterTree3_102 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_101 : ∀ s ∈ t3_101.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_101 filterTree3_99 filterTree3_103
theorem filterTree3_105 : ∀ s ∈ t3_105.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_105 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_106 : ∀ s ∈ t3_106.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_106 filterTree3_105 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_108 : ∀ s ∈ t3_108.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_108 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_109 : ∀ s ∈ t3_109.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_109 filterTree3_108 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_107 : ∀ s ∈ t3_107.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_107 filterTree3_106 filterTree3_109
theorem filterTree3_104 : ∀ s ∈ t3_104.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_104 filterTree3_101 filterTree3_107
theorem filterTree3_111 : ∀ s ∈ t3_111.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_111 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_112 : ∀ s ∈ t3_112.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_112 filterTree3_111 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_114 : ∀ s ∈ t3_114.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_114 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_115 : ∀ s ∈ t3_115.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_115 filterTree3_114 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_113 : ∀ s ∈ t3_113.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_113 filterTree3_112 filterTree3_115
theorem filterTree3_117 : ∀ s ∈ t3_117.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_117 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_118 : ∀ s ∈ t3_118.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_118 filterTree3_117 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_120 : ∀ s ∈ t3_120.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_120 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_121 : ∀ s ∈ t3_121.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_121 filterTree3_120 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_119 : ∀ s ∈ t3_119.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_119 filterTree3_118 filterTree3_121
theorem filterTree3_116 : ∀ s ∈ t3_116.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_116 filterTree3_113 filterTree3_119
theorem filterTree3_110 : ∀ s ∈ t3_110.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_110 filterTree3_104 filterTree3_116
theorem filterTree3_123 : ∀ s ∈ t3_123.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_123 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_124 : ∀ s ∈ t3_124.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_124 filterTree3_123 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_126 : ∀ s ∈ t3_126.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_126 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_127 : ∀ s ∈ t3_127.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_127 filterTree3_126 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_125 : ∀ s ∈ t3_125.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_125 filterTree3_124 filterTree3_127
theorem filterTree3_129 : ∀ s ∈ t3_129.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_129 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_130 : ∀ s ∈ t3_130.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_130 filterTree3_129 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_132 : ∀ s ∈ t3_132.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_132 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_133 : ∀ s ∈ t3_133.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_133 filterTree3_132 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_131 : ∀ s ∈ t3_131.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_131 filterTree3_130 filterTree3_133
theorem filterTree3_128 : ∀ s ∈ t3_128.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_128 filterTree3_125 filterTree3_131
theorem filterTree3_135 : ∀ s ∈ t3_135.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_135 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_136 : ∀ s ∈ t3_136.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_136 filterTree3_135 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_138 : ∀ s ∈ t3_138.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_138 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_139 : ∀ s ∈ t3_139.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_139 filterTree3_138 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_137 : ∀ s ∈ t3_137.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_137 filterTree3_136 filterTree3_139
theorem filterTree3_141 : ∀ s ∈ t3_141.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_141 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_142 : ∀ s ∈ t3_142.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_142 filterTree3_141 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_144 : ∀ s ∈ t3_144.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_144 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_145 : ∀ s ∈ t3_145.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_145 filterTree3_144 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_143 : ∀ s ∈ t3_143.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_143 filterTree3_142 filterTree3_145
theorem filterTree3_140 : ∀ s ∈ t3_140.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_140 filterTree3_137 filterTree3_143
theorem filterTree3_134 : ∀ s ∈ t3_134.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_134 filterTree3_128 filterTree3_140
theorem filterTree3_122 : ∀ s ∈ t3_122.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_122 filterTree3_110 filterTree3_134
theorem filterTree3_147 : ∀ s ∈ t3_147.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_147 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_149 : ∀ s ∈ t3_149.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_149 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_148 : ∀ s ∈ t3_148.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_148 filterTree3_147 filterTree3_149
theorem filterTree3_151 : ∀ s ∈ t3_151.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_151 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_152 : ∀ s ∈ t3_152.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_152 filterTree3_151 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_150 : ∀ s ∈ t3_150.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_150 filterTree3_148 filterTree3_152
theorem filterTree3_154 : ∀ s ∈ t3_154.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_154 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_155 : ∀ s ∈ t3_155.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_155 filterTree3_154 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_157 : ∀ s ∈ t3_157.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_157 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_158 : ∀ s ∈ t3_158.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_158 filterTree3_157 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_156 : ∀ s ∈ t3_156.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_156 filterTree3_155 filterTree3_158
theorem filterTree3_153 : ∀ s ∈ t3_153.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_153 filterTree3_150 filterTree3_156
theorem filterTree3_160 : ∀ s ∈ t3_160.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_160 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_161 : ∀ s ∈ t3_161.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_161 filterTree3_160 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_163 : ∀ s ∈ t3_163.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_163 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_164 : ∀ s ∈ t3_164.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_164 filterTree3_163 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_162 : ∀ s ∈ t3_162.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_162 filterTree3_161 filterTree3_164
theorem filterTree3_166 : ∀ s ∈ t3_166.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_166 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_167 : ∀ s ∈ t3_167.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_167 filterTree3_166 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_169 : ∀ s ∈ t3_169.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_169 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_170 : ∀ s ∈ t3_170.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_170 filterTree3_169 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_168 : ∀ s ∈ t3_168.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_168 filterTree3_167 filterTree3_170
theorem filterTree3_165 : ∀ s ∈ t3_165.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_165 filterTree3_162 filterTree3_168
theorem filterTree3_159 : ∀ s ∈ t3_159.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_159 filterTree3_153 filterTree3_165
theorem filterTree3_172 : ∀ s ∈ t3_172.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_172 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_173 : ∀ s ∈ t3_173.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_173 filterTree3_172 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_175 : ∀ s ∈ t3_175.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_175 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_176 : ∀ s ∈ t3_176.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_176 filterTree3_175 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_174 : ∀ s ∈ t3_174.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_174 filterTree3_173 filterTree3_176
theorem filterTree3_178 : ∀ s ∈ t3_178.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_178 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_179 : ∀ s ∈ t3_179.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_179 filterTree3_178 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_181 : ∀ s ∈ t3_181.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_181 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_182 : ∀ s ∈ t3_182.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_182 filterTree3_181 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_180 : ∀ s ∈ t3_180.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_180 filterTree3_179 filterTree3_182
theorem filterTree3_177 : ∀ s ∈ t3_177.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_177 filterTree3_174 filterTree3_180
theorem filterTree3_184 : ∀ s ∈ t3_184.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_184 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_185 : ∀ s ∈ t3_185.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_185 filterTree3_184 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_187 : ∀ s ∈ t3_187.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_187 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_188 : ∀ s ∈ t3_188.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_188 filterTree3_187 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_186 : ∀ s ∈ t3_186.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_186 filterTree3_185 filterTree3_188
theorem filterTree3_190 : ∀ s ∈ t3_190.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_190 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_191 : ∀ s ∈ t3_191.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_191 filterTree3_190 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_193 : ∀ s ∈ t3_193.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_193 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_194 : ∀ s ∈ t3_194.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_194 filterTree3_193 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_192 : ∀ s ∈ t3_192.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_192 filterTree3_191 filterTree3_194
theorem filterTree3_189 : ∀ s ∈ t3_189.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_189 filterTree3_186 filterTree3_192
theorem filterTree3_183 : ∀ s ∈ t3_183.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_183 filterTree3_177 filterTree3_189
theorem filterTree3_171 : ∀ s ∈ t3_171.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_171 filterTree3_159 filterTree3_183
theorem filterTree3_146 : ∀ s ∈ t3_146.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_146 filterTree3_122 filterTree3_171
theorem filterTree3_97 : ∀ s ∈ t3_97.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_97 filterTree3_48 filterTree3_146
theorem filterTree3_196 : ∀ s ∈ t3_196.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_196 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_198 : ∀ s ∈ t3_198.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_198 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_197 : ∀ s ∈ t3_197.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_197 filterTree3_196 filterTree3_198
theorem filterTree3_200 : ∀ s ∈ t3_200.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_200 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_201 : ∀ s ∈ t3_201.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_201 filterTree3_200 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_199 : ∀ s ∈ t3_199.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_199 filterTree3_197 filterTree3_201
theorem filterTree3_203 : ∀ s ∈ t3_203.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_203 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_204 : ∀ s ∈ t3_204.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_204 filterTree3_203 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_206 : ∀ s ∈ t3_206.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_206 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_207 : ∀ s ∈ t3_207.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_207 filterTree3_206 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_205 : ∀ s ∈ t3_205.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_205 filterTree3_204 filterTree3_207
theorem filterTree3_202 : ∀ s ∈ t3_202.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_202 filterTree3_199 filterTree3_205
theorem filterTree3_209 : ∀ s ∈ t3_209.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_209 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_210 : ∀ s ∈ t3_210.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_210 filterTree3_209 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_212 : ∀ s ∈ t3_212.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_212 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_213 : ∀ s ∈ t3_213.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_213 filterTree3_212 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_211 : ∀ s ∈ t3_211.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_211 filterTree3_210 filterTree3_213
theorem filterTree3_215 : ∀ s ∈ t3_215.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_215 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_216 : ∀ s ∈ t3_216.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_216 filterTree3_215 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_218 : ∀ s ∈ t3_218.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_218 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_219 : ∀ s ∈ t3_219.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_219 filterTree3_218 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_217 : ∀ s ∈ t3_217.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_217 filterTree3_216 filterTree3_219
theorem filterTree3_214 : ∀ s ∈ t3_214.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_214 filterTree3_211 filterTree3_217
theorem filterTree3_208 : ∀ s ∈ t3_208.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_208 filterTree3_202 filterTree3_214
theorem filterTree3_221 : ∀ s ∈ t3_221.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_221 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_222 : ∀ s ∈ t3_222.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_222 filterTree3_221 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_224 : ∀ s ∈ t3_224.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_224 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_225 : ∀ s ∈ t3_225.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_225 filterTree3_224 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_223 : ∀ s ∈ t3_223.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_223 filterTree3_222 filterTree3_225
theorem filterTree3_227 : ∀ s ∈ t3_227.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_227 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_228 : ∀ s ∈ t3_228.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_228 filterTree3_227 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_230 : ∀ s ∈ t3_230.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_230 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_231 : ∀ s ∈ t3_231.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_231 filterTree3_230 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_229 : ∀ s ∈ t3_229.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_229 filterTree3_228 filterTree3_231
theorem filterTree3_226 : ∀ s ∈ t3_226.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_226 filterTree3_223 filterTree3_229
theorem filterTree3_233 : ∀ s ∈ t3_233.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_233 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_234 : ∀ s ∈ t3_234.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_234 filterTree3_233 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_236 : ∀ s ∈ t3_236.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_236 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_237 : ∀ s ∈ t3_237.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_237 filterTree3_236 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_235 : ∀ s ∈ t3_235.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_235 filterTree3_234 filterTree3_237
theorem filterTree3_239 : ∀ s ∈ t3_239.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_239 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_240 : ∀ s ∈ t3_240.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_240 filterTree3_239 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_242 : ∀ s ∈ t3_242.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_242 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_243 : ∀ s ∈ t3_243.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_243 filterTree3_242 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_241 : ∀ s ∈ t3_241.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_241 filterTree3_240 filterTree3_243
theorem filterTree3_238 : ∀ s ∈ t3_238.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_238 filterTree3_235 filterTree3_241
theorem filterTree3_232 : ∀ s ∈ t3_232.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_232 filterTree3_226 filterTree3_238
theorem filterTree3_220 : ∀ s ∈ t3_220.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_220 filterTree3_208 filterTree3_232
theorem filterTree3_245 : ∀ s ∈ t3_245.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_245 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_247 : ∀ s ∈ t3_247.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_247 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_246 : ∀ s ∈ t3_246.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_246 filterTree3_245 filterTree3_247
theorem filterTree3_249 : ∀ s ∈ t3_249.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_249 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_250 : ∀ s ∈ t3_250.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_250 filterTree3_249 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_248 : ∀ s ∈ t3_248.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_248 filterTree3_246 filterTree3_250
theorem filterTree3_252 : ∀ s ∈ t3_252.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_252 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_253 : ∀ s ∈ t3_253.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_253 filterTree3_252 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_255 : ∀ s ∈ t3_255.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_255 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_256 : ∀ s ∈ t3_256.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_256 filterTree3_255 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_254 : ∀ s ∈ t3_254.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_254 filterTree3_253 filterTree3_256
theorem filterTree3_251 : ∀ s ∈ t3_251.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_251 filterTree3_248 filterTree3_254
theorem filterTree3_258 : ∀ s ∈ t3_258.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_258 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_259 : ∀ s ∈ t3_259.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_259 filterTree3_258 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_261 : ∀ s ∈ t3_261.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_261 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_262 : ∀ s ∈ t3_262.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_262 filterTree3_261 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_260 : ∀ s ∈ t3_260.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_260 filterTree3_259 filterTree3_262
theorem filterTree3_264 : ∀ s ∈ t3_264.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_264 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_265 : ∀ s ∈ t3_265.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_265 filterTree3_264 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_267 : ∀ s ∈ t3_267.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_267 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_268 : ∀ s ∈ t3_268.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_268 filterTree3_267 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_266 : ∀ s ∈ t3_266.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_266 filterTree3_265 filterTree3_268
theorem filterTree3_263 : ∀ s ∈ t3_263.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_263 filterTree3_260 filterTree3_266
theorem filterTree3_257 : ∀ s ∈ t3_257.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_257 filterTree3_251 filterTree3_263
theorem filterTree3_270 : ∀ s ∈ t3_270.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_270 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_271 : ∀ s ∈ t3_271.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_271 filterTree3_270 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_273 : ∀ s ∈ t3_273.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_273 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_274 : ∀ s ∈ t3_274.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_274 filterTree3_273 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_272 : ∀ s ∈ t3_272.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_272 filterTree3_271 filterTree3_274
theorem filterTree3_276 : ∀ s ∈ t3_276.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_276 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_277 : ∀ s ∈ t3_277.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_277 filterTree3_276 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_279 : ∀ s ∈ t3_279.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_279 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_280 : ∀ s ∈ t3_280.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_280 filterTree3_279 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_278 : ∀ s ∈ t3_278.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_278 filterTree3_277 filterTree3_280
theorem filterTree3_275 : ∀ s ∈ t3_275.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_275 filterTree3_272 filterTree3_278
theorem filterTree3_282 : ∀ s ∈ t3_282.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_282 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_283 : ∀ s ∈ t3_283.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_283 filterTree3_282 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_285 : ∀ s ∈ t3_285.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_285 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_286 : ∀ s ∈ t3_286.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_286 filterTree3_285 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_284 : ∀ s ∈ t3_284.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_284 filterTree3_283 filterTree3_286
theorem filterTree3_288 : ∀ s ∈ t3_288.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_288 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_289 : ∀ s ∈ t3_289.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_289 filterTree3_288 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_291 : ∀ s ∈ t3_291.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_291 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_292 : ∀ s ∈ t3_292.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_292 filterTree3_291 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_290 : ∀ s ∈ t3_290.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_290 filterTree3_289 filterTree3_292
theorem filterTree3_287 : ∀ s ∈ t3_287.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_287 filterTree3_284 filterTree3_290
theorem filterTree3_281 : ∀ s ∈ t3_281.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_281 filterTree3_275 filterTree3_287
theorem filterTree3_269 : ∀ s ∈ t3_269.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_269 filterTree3_257 filterTree3_281
theorem filterTree3_244 : ∀ s ∈ t3_244.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_244 filterTree3_220 filterTree3_269
theorem filterTree3_294 : ∀ s ∈ t3_294.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_294 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_296 : ∀ s ∈ t3_296.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_296 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_295 : ∀ s ∈ t3_295.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_295 filterTree3_294 filterTree3_296
theorem filterTree3_298 : ∀ s ∈ t3_298.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_298 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_299 : ∀ s ∈ t3_299.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_299 filterTree3_298 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_297 : ∀ s ∈ t3_297.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_297 filterTree3_295 filterTree3_299
theorem filterTree3_301 : ∀ s ∈ t3_301.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_301 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_302 : ∀ s ∈ t3_302.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_302 filterTree3_301 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_304 : ∀ s ∈ t3_304.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_304 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_305 : ∀ s ∈ t3_305.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_305 filterTree3_304 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_303 : ∀ s ∈ t3_303.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_303 filterTree3_302 filterTree3_305
theorem filterTree3_300 : ∀ s ∈ t3_300.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_300 filterTree3_297 filterTree3_303
theorem filterTree3_307 : ∀ s ∈ t3_307.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_307 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_308 : ∀ s ∈ t3_308.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_308 filterTree3_307 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_310 : ∀ s ∈ t3_310.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_310 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_311 : ∀ s ∈ t3_311.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_311 filterTree3_310 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_309 : ∀ s ∈ t3_309.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_309 filterTree3_308 filterTree3_311
theorem filterTree3_313 : ∀ s ∈ t3_313.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_313 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_314 : ∀ s ∈ t3_314.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_314 filterTree3_313 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_316 : ∀ s ∈ t3_316.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_316 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_317 : ∀ s ∈ t3_317.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_317 filterTree3_316 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_315 : ∀ s ∈ t3_315.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_315 filterTree3_314 filterTree3_317
theorem filterTree3_312 : ∀ s ∈ t3_312.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_312 filterTree3_309 filterTree3_315
theorem filterTree3_306 : ∀ s ∈ t3_306.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_306 filterTree3_300 filterTree3_312
theorem filterTree3_319 : ∀ s ∈ t3_319.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_319 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_320 : ∀ s ∈ t3_320.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_320 filterTree3_319 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_322 : ∀ s ∈ t3_322.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_322 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_323 : ∀ s ∈ t3_323.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_323 filterTree3_322 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_321 : ∀ s ∈ t3_321.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_321 filterTree3_320 filterTree3_323
theorem filterTree3_325 : ∀ s ∈ t3_325.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_325 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_326 : ∀ s ∈ t3_326.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_326 filterTree3_325 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_328 : ∀ s ∈ t3_328.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_328 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_329 : ∀ s ∈ t3_329.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_329 filterTree3_328 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_327 : ∀ s ∈ t3_327.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_327 filterTree3_326 filterTree3_329
theorem filterTree3_324 : ∀ s ∈ t3_324.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_324 filterTree3_321 filterTree3_327
theorem filterTree3_331 : ∀ s ∈ t3_331.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_331 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_332 : ∀ s ∈ t3_332.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_332 filterTree3_331 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_334 : ∀ s ∈ t3_334.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_334 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_335 : ∀ s ∈ t3_335.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_335 filterTree3_334 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_333 : ∀ s ∈ t3_333.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_333 filterTree3_332 filterTree3_335
theorem filterTree3_337 : ∀ s ∈ t3_337.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_337 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_338 : ∀ s ∈ t3_338.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_338 filterTree3_337 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_340 : ∀ s ∈ t3_340.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_340 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_341 : ∀ s ∈ t3_341.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_341 filterTree3_340 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_339 : ∀ s ∈ t3_339.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_339 filterTree3_338 filterTree3_341
theorem filterTree3_336 : ∀ s ∈ t3_336.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_336 filterTree3_333 filterTree3_339
theorem filterTree3_330 : ∀ s ∈ t3_330.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_330 filterTree3_324 filterTree3_336
theorem filterTree3_318 : ∀ s ∈ t3_318.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_318 filterTree3_306 filterTree3_330
theorem filterTree3_343 : ∀ s ∈ t3_343.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_343 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_345 : ∀ s ∈ t3_345.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_345 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_344 : ∀ s ∈ t3_344.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_344 filterTree3_343 filterTree3_345
theorem filterTree3_347 : ∀ s ∈ t3_347.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_347 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_348 : ∀ s ∈ t3_348.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_348 filterTree3_347 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_346 : ∀ s ∈ t3_346.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_346 filterTree3_344 filterTree3_348
theorem filterTree3_350 : ∀ s ∈ t3_350.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_350 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_351 : ∀ s ∈ t3_351.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_351 filterTree3_350 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_353 : ∀ s ∈ t3_353.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_353 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_354 : ∀ s ∈ t3_354.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_354 filterTree3_353 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_352 : ∀ s ∈ t3_352.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_352 filterTree3_351 filterTree3_354
theorem filterTree3_349 : ∀ s ∈ t3_349.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_349 filterTree3_346 filterTree3_352
theorem filterTree3_356 : ∀ s ∈ t3_356.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_356 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_357 : ∀ s ∈ t3_357.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_357 filterTree3_356 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_359 : ∀ s ∈ t3_359.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_359 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_360 : ∀ s ∈ t3_360.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_360 filterTree3_359 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_358 : ∀ s ∈ t3_358.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_358 filterTree3_357 filterTree3_360
theorem filterTree3_362 : ∀ s ∈ t3_362.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_362 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_363 : ∀ s ∈ t3_363.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_363 filterTree3_362 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_365 : ∀ s ∈ t3_365.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_365 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_366 : ∀ s ∈ t3_366.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_366 filterTree3_365 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_364 : ∀ s ∈ t3_364.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_364 filterTree3_363 filterTree3_366
theorem filterTree3_361 : ∀ s ∈ t3_361.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_361 filterTree3_358 filterTree3_364
theorem filterTree3_355 : ∀ s ∈ t3_355.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_355 filterTree3_349 filterTree3_361
theorem filterTree3_368 : ∀ s ∈ t3_368.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_368 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_369 : ∀ s ∈ t3_369.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_369 filterTree3_368 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_371 : ∀ s ∈ t3_371.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_371 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_372 : ∀ s ∈ t3_372.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_372 filterTree3_371 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_370 : ∀ s ∈ t3_370.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_370 filterTree3_369 filterTree3_372
theorem filterTree3_374 : ∀ s ∈ t3_374.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_374 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_375 : ∀ s ∈ t3_375.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_375 filterTree3_374 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_377 : ∀ s ∈ t3_377.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_377 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_378 : ∀ s ∈ t3_378.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_378 filterTree3_377 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_376 : ∀ s ∈ t3_376.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_376 filterTree3_375 filterTree3_378
theorem filterTree3_373 : ∀ s ∈ t3_373.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_373 filterTree3_370 filterTree3_376
theorem filterTree3_380 : ∀ s ∈ t3_380.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_380 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_381 : ∀ s ∈ t3_381.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_381 filterTree3_380 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_383 : ∀ s ∈ t3_383.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_383 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_384 : ∀ s ∈ t3_384.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_384 filterTree3_383 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_382 : ∀ s ∈ t3_382.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_382 filterTree3_381 filterTree3_384
theorem filterTree3_386 : ∀ s ∈ t3_386.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_386 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_387 : ∀ s ∈ t3_387.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_387 filterTree3_386 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_389 : ∀ s ∈ t3_389.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_389 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true)) (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_390 : ∀ s ∈ t3_390.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_390 filterTree3_389 (allEmpty (fun s => paired s → tree4.has s (stamp s)=true))
theorem filterTree3_388 : ∀ s ∈ t3_388.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_388 filterTree3_387 filterTree3_390
theorem filterTree3_385 : ∀ s ∈ t3_385.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_385 filterTree3_382 filterTree3_388
theorem filterTree3_379 : ∀ s ∈ t3_379.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_379 filterTree3_373 filterTree3_385
theorem filterTree3_367 : ∀ s ∈ t3_367.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_367 filterTree3_355 filterTree3_379
theorem filterTree3_342 : ∀ s ∈ t3_342.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_342 filterTree3_318 filterTree3_367
theorem filterTree3_293 : ∀ s ∈ t3_293.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_293 filterTree3_244 filterTree3_342
theorem filterTree3_195 : ∀ s ∈ t3_195.items, (fun s => paired s → tree4.has s (stamp s)=true) s := allNode _ filter3_195 filterTree3_97 filterTree3_293
theorem pass3 : ∀ s∈tree3.items, paired s → tree4.has s (stamp s)=true := filterTree3_195
end HardinShapeCert
#print axioms HardinShapeCert.next3

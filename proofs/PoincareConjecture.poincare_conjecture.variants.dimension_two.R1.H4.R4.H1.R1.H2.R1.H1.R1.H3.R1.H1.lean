import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-! Realizing the union of a family of simplices by gluing whole common edges. -/

namespace PoincareFaceGluing
open Set

variable {V : Type} [Fintype V] (F : Finset (Finset V))

abbrev Face := {f : Finset V // f ∈ F}
abbrev Carrier := {x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∃ f ∈ F, ∀ u ∉ f, x u = 0}
abbrev Piece (f : Face F) := {x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∀ u ∉ f.1, x u = 0}
abbrev Copies := Σ f : Face F, Piece F f

def Across (x y : Copies F) : Prop :=
  x.2.1 = y.2.1 ∧ ∃ e : Finset V, e.card = 2 ∧ e ⊆ x.1.1 ∧ e ⊆ y.1.1

def gluePoint (x : Copies F) : Carrier F :=
  ⟨x.2.1, x.2.2.1, x.1.1, x.1.2, x.2.2.2⟩

theorem continuous_gluePoint : Continuous (gluePoint F) := by
  apply continuous_sigma
  intro f
  exact continuous_subtype_val.subtype_mk _

theorem compact_piece (f : Face F) : CompactSpace (Piece F f) := by
  have h (v : V) : IsClosed {x : V → ℝ | x v = 0} :=
    isClosed_eq (continuous_apply v) continuous_const
  have hclosed : IsClosed {x : V → ℝ | ∀ v ∉ f.1, x v = 0} := by
    simpa only [Set.ofPred_forall] using
      (isClosed_iInter (fun v => isClosed_iInter (fun _ : v ∉ f.1 => h v)))
  exact isCompact_iff_compactSpace.mp ((isCompact_stdSimplex ℝ V).inter_right hclosed)

theorem samePoint
    (star : ∀ (v : V) (f g : Face F), v ∈ f.1 → v ∈ g.1 →
      Relation.ReflTransGen (fun a b : Face F =>
        ∃ e : Finset V, e.card = 2 ∧ v ∈ e ∧ e ⊆ a.1 ∧ e ⊆ b.1) f g)
    (a b : Copies F) (h : a.2.1 = b.2.1) :
    Quot.mk (Across F) a = Quot.mk (Across F) b := by
  classical
  rcases a with ⟨f, x, hx, hf⟩
  rcases b with ⟨g, y, hy, hg⟩
  change x = y at h
  subst y
  by_cases he : ∃ e : Finset V, e.card = 2 ∧ e ⊆ f.1 ∧ e ⊆ g.1
  · exact Quot.sound (show Across F _ _ from ⟨rfl, he⟩)
  have hv : ∃ v, x v ≠ 0 := by
    by_contra! hzero
    have hsum := hx.2
    simp [hzero] at hsum
  obtain ⟨v, hv⟩ := hv
  have hs {u : V} (hu : x u ≠ 0) : u ∈ f.1 ∧ u ∈ g.1 :=
    ⟨by_contra fun hn => hu (hf u hn), by_contra fun hn => hu (hg u hn)⟩
  obtain ⟨hvf, hvg⟩ := hs hv
  have onlyv {u : V} (hu : x u ≠ 0) : u = v := by
    by_contra hne
    obtain ⟨huf, hug⟩ := hs hu
    exact he ⟨{u,v}, by simp [hne], Finset.insert_subset_iff.mpr ⟨huf, Finset.singleton_subset_iff.mpr hvf⟩,
      Finset.insert_subset_iff.mpr ⟨hug, Finset.singleton_subset_iff.mpr hvg⟩⟩
  have support (t : Face F) (hvt : v ∈ t.1) : ∀ u ∉ t.1, x u = 0 := by
    intro u hut
    by_contra hne
    exact hut ((onlyv hne).symm ▸ hvt)
  let mk (t : Face F) (ht : v ∈ t.1) : Quot (Across F) :=
    Quot.mk _ ⟨t, x, hx, support t ht⟩
  have walk (t : Face F)
      (ht : Relation.ReflTransGen (fun a b : Face F =>
        ∃ e : Finset V, e.card = 2 ∧ v ∈ e ∧ e ⊆ a.1 ∧ e ⊆ b.1) f t) :
      ∃ ht' : v ∈ t.1, mk f hvf = mk t ht' := by
    induction ht with
    | refl => exact ⟨hvf,rfl⟩
    | tail _ hstep ih =>
      obtain ⟨hv', hprev⟩ := ih
      obtain ⟨e, hc, hve, he₁, he₂⟩ := hstep
      exact ⟨he₂ hve, hprev.trans (Quot.sound (show Across F _ _ from ⟨rfl,e,hc,he₁,he₂⟩))⟩
  obtain ⟨_, hpath⟩ := walk g (star v f g hvf hvg)
  exact hpath

theorem homeomorphic
    (star : ∀ (v : V) (f g : Face F), v ∈ f.1 → v ∈ g.1 →
      Relation.ReflTransGen (fun a b : Face F =>
        ∃ e : Finset V, e.card = 2 ∧ v ∈ e ∧ e ⊆ a.1 ∧ e ⊆ b.1) f g) :
    Nonempty (Quot (Across F) ≃ₜ Carrier F) := by
  classical
  letI (f : Face F) : CompactSpace (Piece F f) := compact_piece F f
  let map : Quot (Across F) → Carrier F :=
    Quot.lift (gluePoint F) (fun _ _ h => Subtype.ext h.1)
  have hinj : Function.Injective map := by
    rintro ⟨a⟩ ⟨b⟩ h
    exact samePoint F star a b (congrArg Subtype.val h)
  have hsurj : Function.Surjective map := by
    intro x
    obtain ⟨f, hF, hs⟩ := x.2.2
    exact ⟨Quot.mk _ ⟨⟨f,hF⟩, x.1, x.2.1, hs⟩, rfl⟩
  let e := Equiv.ofBijective map ⟨hinj,hsurj⟩
  have hcont : Continuous map := continuous_quot_lift _ (continuous_gluePoint F)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) hcont⟩

end PoincareFaceGluing

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro V _ _ F
  dsimp only
  intro stars
  exact PoincareFaceGluing.homeomorphic F stars

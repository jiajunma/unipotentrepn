import CombUnipotent.Theory.GoodSobolevDomain

/-! # The closed space of weak derivatives and the open mapping theorem -/

noncomputable section

namespace BMSZ.Theory.GoodSobolev
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Analysis.OpenCell Analysis.OpenCell.Closure Analysis.OpenCell.Compact
open Filter Topology
open scoped InnerProductSpace

variable {E H ι : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (j : E →L[ℂ] H)
  (D : ι → E →L[ℂ] E)

theorem unique (hj : DenseRange j) {u v : List ι → H}
    (hu : u ∈ domain j D) (hv : v ∈ domain j D) (e : u [] = v []) : u = v := by
  funext w
  induction w with
  | nil => exact e
  | cons i w h =>
    apply ext_inner_left ℂ
    intro z
    refine hj.induction_on z (p := fun a ↦ ⟪a,u (i :: w)⟫_ℂ = ⟪a,v (i :: w)⟫_ℂ)
      (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) ?_
    intro x
    rw [hu i w x,hv i w x,h]

def restrict (h : Skew j D) : E →L[ℂ] domain j D :=
  (jet j D).codRestrict _ (jet_mem j D h)

theorem bijective (h : Skew j D) (hj : DenseRange j) (hi : Function.Injective j)
    (hl : Lifts j D) : Function.Bijective (restrict j D h) := by
  constructor
  · intro x y e
    apply hi
    exact congrFun (congrArg Subtype.val e) []
  intro u
  obtain ⟨x,hx⟩ := hl _ u.prop
  exact ⟨x,Subtype.ext (unique j D hj (jet_mem j D h x) u.prop hx)⟩

variable [IsUniformAddGroup E] [ContinuousSMul ℂ E] [FirstCountableTopology E]
  [CompleteSpace E] [CompleteSpace H] [Countable ι]

theorem inducing (h : Skew j D) (hj : DenseRange j) (hi : Function.Injective j)
    (hl : Lifts j D) : Topology.IsInducing (jet j D).toLinearMap := by
  have : CompleteSpace (domain j D) := (closed j D).isComplete.completeSpace_coe
  have : FirstCountableTopology (domain j D) :=
    TopologicalSpace.firstCountableTopology_induced _ _ Subtype.val
  have : IsUniformAddGroup (domain j D) := .comap (domain j D).toAddSubgroup.subtype
  have : BaireSpace (domain j D) := frechet_baire _
  obtain ⟨hin,hout⟩ := bijective j D h hj hi hl
  have hb := Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (restrict j D h).continuous hin (open_of_surjective _ hout)
  exact Topology.IsInducing.subtypeVal.comp hb.isInducing

end BMSZ.Theory.GoodSobolev

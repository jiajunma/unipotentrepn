import CombUnipotent.CountingProof.UnitaryMerge
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Analysis.Complex.Basic

/-! # Topology of the determinant sheets in Counting 6.1 and 6.3

Use the subspace topology from the matrix units and the phase.
The projection to the ordinary group is a topological covering map.
-/

noncomputable section

namespace BMSZ.Counting.Standard.UnitaryBlocks
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix

variable {b g : GroupLabel}
open Topology
variable {cv : Bool}

theorem closed_unitary (g : GroupLabel) : IsClosed {A | Signature.Unitary g A} := by
  unfold Signature.Unitary
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun v ↦ ?_
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun w ↦ isClosed_eq ?_ continuous_const
  have hm (x : V g) : Continuous fun A : Sq g ↦ A *ᵥ x :=
    continuous_id.matrix_mulVec continuous_const
  unfold Q
  exact continuous_finsetSum _ fun i _ ↦
    (continuous_const.mul ((continuous_apply i).comp (hm v))).mul
      (continuous_star.comp ((continuous_apply i).comp (hm w)))

theorem closed_group (g : GroupLabel) : IsClosed (group g : Set ((Sq g)ˣ × ℂˣ)) := by
  have hA : Continuous fun x : (Sq g)ˣ × ℂˣ ↦ x.1.val := Units.continuous_val.comp continuous_fst
  have hz : Continuous fun x : (Sq g)ˣ × ℂˣ ↦ x.2.val := Units.continuous_val.comp continuous_snd
  change IsClosed ({x | Signature.Unitary g x.1.val} ∩ {x | Phase g x.1.val x.2.val} :
    Set ((Sq g)ˣ × ℂˣ))
  refine ((closed_unitary g).preimage hA).inter ?_
  unfold Phase
  cases h : g.1
  · exact isClosed_eq hz continuous_const
  · exact isClosed_eq (hz.pow 2) hA.matrix_det

theorem projection_cont (g : GroupLabel) : Continuous (projection g) :=
  Units.continuous_val.comp (continuous_fst.comp continuous_subtypeVal)

theorem scalar_cont (g : GroupLabel) : Continuous (scalar g) :=
  Units.continuous_val.comp (continuous_snd.comp continuous_subtypeVal)

theorem into_group {E : Type*} [Group E] [TopologicalSpace E] [ContinuousInv E]
    (f : E →* group g) (hm : Continuous fun x ↦ projection g (f x))
    (hs : Continuous fun x ↦ scalar g (f x)) : Continuous f := by
  let A := (MonoidHom.fst _ _).comp ((group g).subtype.comp f)
  let z := (MonoidHom.snd _ _).comp ((group g).subtype.comp f)
  have hA : Continuous A := Continuous.of_coeHom_comp (f := A) hm
  have hz : Continuous z := Continuous.of_coeHom_comp (f := z) hs
  exact (hA.prodMk hz).subtype_mk (fun x ↦ (f x).property)

theorem forget_cont (g : GroupLabel) : Continuous (Opposition.forget g) :=
  into_group _ (projection_cont g) continuous_const

theorem diagonal_cont {E : Type*} [TopologicalSpace E] {A : E → Sq b} {D : E → Sq g}
    (ha : Continuous A) (hd : Continuous D) :
    Continuous fun x ↦ diagonal cv (A x) (D x) := by
  unfold diagonal
  apply Continuous.matrix_submatrix
  exact ha.matrix_fromBlocks continuous_const continuous_const hd

theorem merge_cont (h : cv = true → b.1 = true ∧ g.1 = true) : Continuous (merge cv h) := by
  apply into_group
  · simp only [merge_matrix]
    exact diagonal_cont ((projection_cont b).comp continuous_fst)
      ((projection_cont g).comp continuous_snd)
  · simp only [merge_phase]
    cases cv
    · exact continuous_const
    · exact ((scalar_cont b).comp continuous_fst).mul ((scalar_cont g).comp continuous_snd)

/-- A convenient covering criterion for the matrix groups below. -/
theorem covering_of_finite {E H : Type*} [Group E] [Group H]
    [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    [WeaklyLocallyCompactSpace E] [SigmaCompactSpace E]
    [TopologicalSpace H] [T2Space H] [ContinuousMul H] [WeaklyLocallyCompactSpace H]
    (f : E →* H) (hc : Continuous f) (ho : Function.Surjective f)
    (hk : (f.ker : Set E).Finite) : IsCoveringMap f := by
  have hq := (f.isOpenMap_of_sigmaCompact ho hc).isQuotientMap hc ho
  exact (hq.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hk.isDiscrete).isCoveringMap

theorem locally_compact (g : GroupLabel) : LocallyCompactSpace (group g) := by
  let : LocallyCompactSpace (Sq g) := inferInstanceAs (LocallyCompactSpace (Axis g → Axis g → ℂ))
  exact (closed_group g).locallyCompactSpace

theorem second_countable (g : GroupLabel) : SecondCountableTopology (group g) := by
  let : SecondCountableTopology (Sq g) :=
    inferInstanceAs (SecondCountableTopology (Axis g → Axis g → ℂ))
  let : SecondCountableTopology (Sq g)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  let : SecondCountableTopology (Sq g)ˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  let : SecondCountableTopology ℂᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  let : SecondCountableTopology ℂˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  exact inferInstanceAs (SecondCountableTopology (group g : Set ((Sq g)ˣ × ℂˣ)))

theorem forget_covering (g : GroupLabel) : IsCoveringMap (Opposition.forget g) := by
  let : LocallyCompactSpace (group g) := locally_compact g
  let : SecondCountableTopology (group g) := second_countable g
  let : LocallyCompactSpace (group (Opposition.plain g)) := locally_compact _
  apply covering_of_finite _ (forget_cont g) (Opposition.forget_onto g)
  refine (Set.Finite.insert (1 : ℂ) (Set.finite_singleton (-1))).of_injOn
    (f := scalar g) (fun x hx ↦ ?_) ?_
  · exact Opposition.phase_kernel hx
  · intro x hx y hy e
    exact Opposition.phase_injective ((show Opposition.forget g x = 1 from hx).trans
      (show Opposition.forget g y = 1 from hy).symm) e

end BMSZ.Counting.Standard.UnitaryBlocks

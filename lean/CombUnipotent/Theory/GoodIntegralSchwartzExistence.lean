import CombUnipotent.Theory.GoodIntegralSchwartzConverse
import CombUnipotent.Theory.GoodIntegralSchwartzClosed
import CombUnipotent.Theory.GoodIntegralSchwartzRealization

/-! # A complete space of all Schwartz functions on a matrix group -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Schwartz

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {B : G →* (W →L[ℝ] W)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V] [CompleteSpace W] {u : V → G}

/-- The topology is part of the construction. The group may have a
nontrivial kernel in the proper matrix representation. -/
structure Space (r : G → ℝ) where
  L : Type
  [add : AddCommGroup L]
  [moduleL : Module ℂ L]
  [uniform : UniformSpace L]
  [groupL : IsUniformAddGroup L]
  [convex : PolynormableSpace ℂ L]
  [countable : FirstCountableTopology L]
  [t2 : T2Space L]
  [complete : CompleteSpace L]
  e : G → L →L[ℂ] ℂ
  full : Full r e

attribute [instance] Space.add Space.moduleL Space.uniform Space.groupL Space.convex
  Space.countable Space.t2 Space.complete

/-- Both inclusions are proved using the same evaluation maps. -/
theorem exists_space (hB : Continuous B) (hu : Extension.Product {d | Direction d} u)
    (c : Extension.MatrixFrame B u) : Nonempty (Space (size B)) := by
  obtain ⟨D,hD,he,hw⟩ := CompactJet.finite_word hu
  have hd : ∀ d ∈ D, Direction d := fun _ h ↦ he h
  let : Finite ↥D := hD.to_subtype
  let T := jets (size B) D
  let : IsUniformAddGroup ↥T := .comap T.toAddSubgroup.subtype
  have hc : IsClosed (T : Set (List ↥D → ℕ → G →ᵇ ℂ)) := jets_closed hd
  have : CompleteSpace ↥T := hc.isComplete.completeSpace_coe
  have : FirstCountableTopology ↥T :=
    TopologicalSpace.firstCountableTopology_induced _ (List ↥D → ℕ → G →ᵇ ℂ) Subtype.val
  exact ⟨{
    L := ↥T
    e := read (size B) D
    full := ⟨inferInstance,separates,rapid hB hd hw c,fun _ ↦ realizes hd⟩
  }⟩

end Schwartz

end BMSZ.Theory.GoodIntegral.Directional

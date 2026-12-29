import CombUnipotent.Howe.RelationQuotient
import CombUnipotent.Analysis.NativeRallisJetStrict
import CombUnipotent.Analysis.NativeRallisCompleteDoubling

/-! # All intertwiners from Casselman--Wallach representations to induced sections -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms Analysis.RootDensity
open Analysis.OpenCell.Kernel Analysis.Positive MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {AG UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {Z : Family AG UG RG s xs q} {k : Cases s xs}
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]
open Analysis.QuotientDual Analysis.Symplectic Orbit Orbit.MYD
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
variable {π : AG.G →* (E →L[ℂ] E)} {σ : AG.G →* (H →L[ℂ] H)}
    {u : Z.Coordinates k} {ψ : u.frame.native.large →* ℂ} {Y : Sections UG}

omit [FirstCountableTopology E] [CompleteSpace E]
  [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
set_option maxHeartbeats 800000 in
theorem InducedCharts.closed_images {d : AG.CoverData} {δ : UG.CoverData}
    (hψ : u.frame.native.Natural ψ) (w : InducedCharts π σ u ψ Y)
    (a : CasselmanWallach d π)
    {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    {ρ : UG.G →* (X →L[ℂ] X)} (b : CasselmanWallach δ ρ) :
    ClosedImages ρ Y.τ := by
  intro T he
  have := b.poly
  have := b.separated
  have := b.count
  let : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  have := b.complete
  have := T.isClosed_ker
  have := first_quotient T.ker
  have stable (g : UG.G) (x : X) (hx : x ∈ T.ker) : ρ g x ∈ T.ker := by
    change T (ρ g x) = 0
    rw [he, show T x = 0 from hx, map_zero]
  let τ := Globalization.quotient ρ T.ker stable
  let f := T.ker.liftQL T le_rfl
  have c : CasselmanWallach δ τ := b.descend T.ker.mkQL T.ker.isOpenMap_mkQ
    T.ker.mkQ_surjective (fun _ _ ↦ rfl) (QuotientAddGroup.completeSpace_right _ T.ker.toAddSubgroup)
  have hfi : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨x,rfl⟩ := T.ker.mkQ_surjective y
    exact (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_ker.mpr hy)
  have hf : ∀ g y, f (τ g y) = Y.τ g (f y) := by
    intro g y
    obtain ⟨x,rfl⟩ := T.ker.mkQ_surjective y
    exact he g x
  have eq : Set.range T = Set.range f := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨T.ker.mkQ x,rfl⟩
    rintro ⟨z,rfl⟩
    obtain ⟨x,rfl⟩ := T.ker.mkQ_surjective z
    exact ⟨x,rfl⟩
  rw [eq]
  exact w.closed hψ a c f hfi hf


end BMSZ.Theory.GoodIntegral.Directional

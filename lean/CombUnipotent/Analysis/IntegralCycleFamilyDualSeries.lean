import CombUnipotent.Analysis.IntegralCycleFamilyDualRow
import CombUnipotent.Analysis.IntegralCycleFamilyWeakRallis
import CombUnipotent.Analysis.IntegralCycleFamilyLowerFirst

/-! # The principal series identities for the actual preceding row -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests _root_.BMSZ.Analysis.SectionTen.Moment
open MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open OpenCell OpenCell.Compact OpenCell.Induction
open UniformSpace Cutoff OpenCell.Closure OpenCell.Induction.Packing OpenCell.Kernel
open Diagonal.Forms

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

namespace Family
open Moment.Cycle.Stabilizer

variable {A : Stage} {UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i : Cases s xs} (T : FamilyBounds.Weak.Diagrams A.toClassicalGroup UG RG s xs q i)
  {X : Smooth A}

attribute [local instance] StarExact.full_smul rowUniform conjugateUniform rowGroup

/-- The direct decomposition and the residual case of Lemma 7.9.
Here the charts do not depend on the invariant norm. -/
inductive RowSeries (X : Smooth A) : Prop
  | direct
    (hs : s ≠ .Cstar)
    {L : Characters s → Sections RG} {Y : Characters s → Sections UG}
    (p : ∀ j, T.family.RowSections X (L j) (Y j))
    (e : (∀ k, T.family.space k) ≃L[ℂ] (∀ j, (L j).X))
    (he : ∀ g z, e (piAct T.family.action g z) = piAct (fun j a ↦ (L j).τ a) g (e z))
  | residual
    (hC : s = .Cstar)
    (Z : T.family.Residue (Lower xs))
    (signs : ∀ r, ((Z.H r).sig.p,(Z.H r).sig.q) = r.val)
    {L : Sections RG} {Y : Sections UG}
    (sectionData : T.family.RowSections X L Y)
    {f : (∀ k, T.family.space k) →L[ℂ] L.X} {p : L.X →L[ℂ] (∀ r, Z.space r)}
    (hi : Function.Injective f) (hf : ∀ g u, f (piAct T.family.action g u) = L.τ g (f u))
    (hsurj : Function.Surjective p) (hk : p.ker = f.range)
    (he : ∀ g w, p (L.τ g w) = Z.action g (p w))
    (hg : ∀ (M : Submodule ℂ Y.X), IsClosed (M : Set Y.X) →
      ∀ h : ∀ g y, y ∈ M → Y.τ g y ∈ M, SchwartzGenerated UG.dg
        (RadialGrowth.weight UG.native.coord) UG.native.K.subtype (restricted Y.τ M h))

set_option maxHeartbeats 900000 in
theorem RowSeries.rallis (hsetup : Setup s xs q)
    {xs₀ : DualPart} {t : MarkedCycle} {a : A.toClassicalGroup.CoverData}
    (r : Result X) (ha : (FamilyBounds.assignment a xs₀).has X.π t)
    (b : Witness X) (htop : FamilyBounds.Bar.Sobolev b)
    (hexp : FamilyBounds.Bar.Exponentials A) (z : RowSeries T X) :
    T.family.Rallis X.π (FamilyBounds.Bar.action X) (FamilyBounds.Bar.pair b) := by
  cases z with
  | direct hs p e he =>
    exact .direct hs (fun j ↦ T.family.native_of_row r ha b htop hexp (p j)) e he
  | residual hC Z signs sectionData hi hf hsurj hk he hg =>
    have hl := FamilyBounds.Lower.first Z hsetup hC i ha r.complete
    exact Rallis.of_diagrams T hC Z signs
      (T.family.native_of_row r ha b htop hexp sectionData) hi hf hsurj hk he hg hl

end Family
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen

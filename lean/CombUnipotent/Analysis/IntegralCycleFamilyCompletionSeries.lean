import CombUnipotent.Analysis.IntegralCycleFamilyCompletionFiltered
import CombUnipotent.Analysis.IntegralCycleFamilyDualSeries
import CombUnipotent.Analysis.IntegralCycleFamilyLowerFirst

/-! # The filtered principal series comparison for the actual preceding row -/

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

/-- The native section and Rallis inputs for the two cases of
Lemma 7.9. The residual sequence only uses the original continuous arrows. -/
inductive CompactSeries (X : Smooth A) : Prop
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

set_option maxHeartbeats 1400000 in
/-- In part (d) the compact finite vectors of the closed image suffice.
All the group variables and the growth exponent belong to the given row. -/
theorem CompactSeries.principal
    (hsetup : Setup s xs q)
    (ht : A.cycle ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (a : A.toClassicalGroup.CoverData)
    (ha : (FamilyBounds.assignment a (DualPart.momentDescent xs (q.1+q.2))).has X.π A.cycle)
    (r : Result X) (b : Witness X) (htop : FamilyBounds.Bar.Sobolev b)
    (hexp : FamilyBounds.Bar.Exponentials A)
    (hβ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < A.order)
    (z : CompactSeries T X) :
    T.family.PrincipalData X.π (FamilyBounds.Bar.pair b) A.cycle := by
  let : CompleteSpace X.E := r.complete
  let : IsUniformAddGroup (FamilyBounds.Bar X.E) := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace (FamilyBounds.Bar X.E) := r.complete
  have induce {L : Sections RG} {Y : Sections UG} (h : T.family.RowSections X L Y) :
      T.family.SectionInduction X.π (FamilyBounds.Bar.pair b) A.cycle L Y :=
    T.family.from_sections hsetup ht a ha r.genuine (FamilyBounds.Bar.paired b)
      (FamilyBounds.Bar.bounded b) hβ (T.family.native_of_row r ha b htop hexp h)
  cases z with
  | direct _ p e he =>
    exact T.family.principal_direct (characters_card s) (fun j ↦ induce (p j)) e he
  | residual hC Z _ sectionData hi hf hsurj hk he =>
    have hl := FamilyBounds.Lower.first Z hsetup hC i ha r.complete
    exact T.family.principal_filtered Z hC (induce sectionData) hi hf hsurj
      (FamilyBounds.Lower.open_projection Z _ hsurj) hk he (T.filtered xs)
      (fun r ↦ FamilyBounds.Lower.smaller Z X.π hC (T.phase i).target r (hl r))

end Family
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen

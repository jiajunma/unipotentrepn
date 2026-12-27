import CombUnipotent.Analysis.IntegralCycleFamilyLowerOpen

/-! # Lemma 7.9(d) with standard Harish-Chandra data on the smaller lifts -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests _root_.BMSZ.Analysis.SectionTen.Moment MeasureTheory QuotientDual Topology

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
variable {AG UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {β : ℝ} {t : MarkedCycle} (Fₘ : Family AG UG RG s xs q)

open scoped InnerProductSpace

variable {E U : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [PolynormableSpace ℂ U]
  [IsUniformAddGroup E] [FirstCountableTopology E]
  {ρ : AG.G →* (E →L[ℂ] E)} {σ : AG.G → U →L[ℂ] U} {B : Pairing E U}

attribute [local instance] StarExact.full_smul

/-- The exact sequence and the standard properties of the actual
Harish-Chandra modules suffice. The open mapping assertion and the
graded smaller terms are consequences. -/
theorem Rallis.of_howe
    (hC : s = .Cstar)
    (Z : Fₘ.Residue (Lower xs))
    (signs : ∀ r, ((Z.H r).sig.p,(Z.H r).sig.q) = r.val)
    {L : Sections RG} {Y : Sections UG}
    (sectionData : NativeSections.{0,0,0,0,0,0,0,0} Fₘ ρ σ B L Y)
    {f : (∀ k, Fₘ.space k) →L[ℂ] L.X} {p : L.X →L[ℂ] (∀ r, Z.space r)}
    (hi : Function.Injective f) (hf : ∀ g u, f (piAct Fₘ.action g u) = L.τ g (f u))
    (hsurj : Function.Surjective p) (hk : p.ker = f.range)
    (he : ∀ g w, p (L.τ g w) = Z.action g (p w))
    (hg : ∀ (M : Submodule ℂ Y.X), IsClosed (M : Set Y.X) →
      ∀ h : ∀ g y, y ∈ M → Y.τ g y ∈ M, SchwartzGenerated UG.dg
        (RadialGrowth.weight UG.native.coord) UG.native.K.subtype (restricted Y.τ M h))
    (a : UG.CoverData)
    (hw : FamilyBounds.Lower.Measured a (doubledOrbit s xs (q.1+q.2)) Fₘ.W)
    (hl : ∀ r, FamilyBounds.Lower.Howe Z ρ r) :
    Fₘ.Rallis ρ σ B :=
  .residual hC Z signs sectionData hi hf hsurj
    (FamilyBounds.Lower.open_projection Z (L := L) p hsurj) hk he hg a hw.visible
    (fun r ↦ FamilyBounds.Lower.smaller Z ρ hC a r (hl r))

end Family
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen

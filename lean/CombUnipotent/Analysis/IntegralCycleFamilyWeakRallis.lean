import CombUnipotent.Analysis.IntegralCycleFamilyWeakDiagrams

/-! # Lemma 7.9(d) for the actual bounded weak assignment -/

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
  {i : Cases s xs} (T : FamilyBounds.Weak.Diagrams AG UG RG s xs q i)

open scoped InnerProductSpace

variable {E U : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [PolynormableSpace ℂ U]
  [IsUniformAddGroup E] [FirstCountableTopology E]
  {ρ : AG.G →* (E →L[ℂ] E)} {σ : AG.G → U →L[ℂ] U} {B : Pairing E U}

attribute [local instance] StarExact.full_smul

/-- In the family built from the native diagrams, neither the weak
cycle test nor the smaller orbit bound is an input to Lemma 7.9(d). -/
theorem Rallis.of_diagrams
    (hC : s = .Cstar)
    (Z : T.family.Residue (Lower xs))
    (signs : ∀ r, ((Z.H r).sig.p,(Z.H r).sig.q) = r.val)
    {L : Sections RG} {Y : Sections UG}
    (sectionData : NativeSections.{0,0,0,0,0,0,0,0} T.family ρ σ B L Y)
    {f : (∀ k, T.family.space k) →L[ℂ] L.X} {p : L.X →L[ℂ] (∀ r, Z.space r)}
    (hi : Function.Injective f) (hf : ∀ g u, f (piAct T.family.action g u) = L.τ g (f u))
    (hsurj : Function.Surjective p) (hk : p.ker = f.range)
    (he : ∀ g w, p (L.τ g w) = Z.action g (p w))
    (hg : ∀ (M : Submodule ℂ Y.X), IsClosed (M : Set Y.X) →
      ∀ h : ∀ g y, y ∈ M → Y.τ g y ∈ M, SchwartzGenerated UG.dg
        (RadialGrowth.weight UG.native.coord) UG.native.K.subtype (restricted Y.τ M h))
    (hl : ∀ r, FamilyBounds.Lower.Howe Z ρ r) :
    T.family.Rallis ρ σ B :=
  .residual hC Z signs sectionData hi hf hsurj
    (FamilyBounds.Lower.open_projection Z (L := L) p hsurj) hk he hg
    (T.phase i).target T.visibility
    (fun r ↦ FamilyBounds.Lower.smaller Z ρ hC (T.phase i).target r (hl r))

end Family
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen

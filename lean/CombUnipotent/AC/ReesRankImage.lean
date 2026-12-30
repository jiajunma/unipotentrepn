import CombUnipotent.AC.ReesWeakImage
import CombUnipotent.AC.ReesWeakTransport

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis Analysis.SectionTen Analysis.QuotientDual
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Moment Moment.Cycle Moment.Cycle.Stabilizer.FamilyBounds
open scoped Classical

variable {U : ClassicalGroup} {G : Type} [Group G] {s : Cover G U.space}
    {X : Type} [AddCommGroup X] [Module ℂ X] {N : HC s X}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    {π : U.G →* (Y →L[ℂ] Y)} (d : U.CoverData) (T : HC.Filtration N)
    (p : X →ₗ[ℂ] Y) (κ : U.native.K → G)
    (b : Differential (U.native.paths d.finite) π)
    {xs : DualPart}

/-- A compatible embedding gives the actual graded ranks independently of the central sign. -/
theorem ranked_of_graded {w : SYD.Cycle}
    (hp : Function.Injective p)
    (hk : ∀ k x, p (N.K (κ k) x) = π (U.native.K.subtype k) (p x))
    (hf : ∀ y, FiniteOrbit U.native.K.subtype π y → y ∈ Set.range p)
    (hD : ∀ a x, p (N.D (HC.direction U.space a) x) = b.act a (p x))
    (hw : (orbitRanks U.space xs).reads T.levels.Gr w) :
    ranked d xs π w := by
  have hb : ∀ a x, p (T.levels.act a x) = b.act a (p x) := by
    intro a x
    rw [T.agrees a]
    exact hD a x
  exact ⟨T.levels.image p b.act hb,
    good_image d T p κ b hb hk hf,
    reads_image T.levels p b.act hb hp hw⟩

end BMSZ.AC.Rees

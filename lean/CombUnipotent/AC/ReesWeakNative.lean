import CombUnipotent.AC.ReesWeakActual
import CombUnipotent.AC.ReesWeakShape

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis Analysis.SectionTen Analysis.QuotientDual
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Moment Moment.Cycle Moment.Cycle.Stabilizer.FamilyBounds
open OrbitFibre.Polarized
open scoped Classical

variable {U : ClassicalGroup} {G : Type} [Group G] {s : Cover G U.space}
    {X : Type} [AddCommGroup X] [Module ℂ X] {N : HC s X}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y] [IsUniformAddGroup Y]
    [PolynormableSpace ℂ Y] [CompleteSpace Y] [T2Space Y] [FirstCountableTopology Y]
    {π : U.G →* (Y →L[ℂ] Y)} (d : U.CoverData)
    (p : X →ₗ[ℂ] Y) (κ : U.native.K → G)
    (b : Differential (U.native.paths d.finite) π)
    {xs : DualPart}
    {R : Type} [Ring R] [Algebra ℂ R] {ι : Affine.RingOf U.space →ₐ[ℂ] R}
    {W Z : ModuleCat.{0} R} {z : KGroup s xs} {z' : KGroup (dualCover s) xs}

/-- The weak assignment on the continuous model agrees exactly with
both reductions and every good filtration on the algebraic module. -/
theorem actual_iff_reductions (T : HC.Filtration N)
    (hp : Function.Injective p)
    (hk : ∀ k x, p (N.K (κ k) x) = π (U.native.K.subtype k) (p x))
    (hf : ∀ y, FiniteOrbit U.native.K.subtype π y → y ∈ Set.range p)
    (hD : ∀ a x, p (N.D (HC.direction U.space a) x) = b.act a (p x))
    (hg : InductionStep.Genuine U.native.defining π)
    (hs : ∀ y, Continuous fun g ↦ π g y)
    (h : weakAgreement ι xs N W Z z z') :
    (Weak.actual d xs).has π (Stabilizer.weak s (orbitRanks U.space xs) z) ∧
    (Weak.actual d xs).has π (Stabilizer.weak (dualCover s) (orbitRanks U.space xs) z') ∧
    ∀ c, ((Weak.actual d xs).has π c ↔ fibreReads ι xs W c) ∧
      ((Weak.actual d xs).has π c ↔ fibreReads ι xs Z c) ∧
      ∀ T' : HC.Filtration N,
        (Weak.actual d xs).has π c ↔ (orbitRanks U.space xs).reads T'.levels.Gr c := by
  rcases h with ⟨w, hz, hz', hW, hZ, hT⟩
  have hwread : (orbitRanks U.space xs).reads T.levels.Gr w :=
    (hT T w).mpr rfl
  have hw : (Weak.actual d xs).has π w :=
    actual_of_graded d T p κ b hp hk hf hD hg hs hwread
  have hchar : ∀ c, (Weak.actual d xs).has π c ↔ c = w := by
    intro c
    constructor
    · intro hc
      exact (Weak.actual d xs).equiv hc hw
        (ContinuousLinearEquiv.refl ℂ Y) (by intro k x; rfl)
    · intro hc
      rw [hc]
      exact hw
  refine ⟨?_, ?_, ?_⟩
  · rw [hz]
    exact hw
  · rw [hz']
    exact hw
  · intro c
    exact ⟨(hchar c).trans (hW c).symm,
      (hchar c).trans (hZ c).symm,
      fun T' => (hchar c).trans (hT T' c).symm⟩

end BMSZ.AC.Rees

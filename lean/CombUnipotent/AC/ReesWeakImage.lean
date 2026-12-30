import CombUnipotent.AC.ReesWeakAxes
import CombUnipotent.Analysis.IntegralCycleFamilyAdjoint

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

/-- The compact-finite image of the given filtration is good for the continuous action. -/
theorem good_image
    (hb : ∀ a x, p (T.levels.act a x) = b.act a (p x))
    (hk : ∀ k x, p (N.K (κ k) x) = π (U.native.K.subtype k) (p x))
    (hf : ∀ y, FiniteOrbit U.native.K.subtype π y → y ∈ Set.range p) :
    Layers.Good (U.native.paths d.finite) U.native.K.subtype π
      (T.levels.image p b.act hb) := by
  refine { one := ?_, mul := ?_, differential := ?_, stable := ?_, finite := ?_, exhaustive := ?_, good := ?_ }
  · intro x
    simp
  · intro g h x
    simp [map_mul]
  · exact ⟨b, rfl⟩
  · intro n k y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact ⟨N.K (κ k) x, T.good.stable (κ k) n x hx, hk k x⟩
  · intro n
    letI := T.good.finite n
    let f : (T.levels.space n) →ₗ[ℂ] (T.levels.space n).map p :=
      (p.domRestrict (T.levels.space n)).codRestrict _
        (fun x => ⟨x.1, x.2, rfl⟩)
    refine Module.Finite.of_surjective f ?_
    rintro ⟨y, hy⟩
    rcases hy with ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  · intro y hy
    rcases hf y hy with ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := T.good.exhaustive x
    exact ⟨n, ⟨x, hn, rfl⟩⟩
  · letI := T.good.fg
    exact Layers.image_finite T.levels p b.act hb

end BMSZ.AC.Rees

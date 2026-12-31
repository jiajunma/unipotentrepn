import CombUnipotent.AC.ReesPartsConjugate
import CombUnipotent.AC.ReesWeakTransport
import CombUnipotent.Analysis.QuotientDualDescent

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.Orbit BMSZ.Analysis BMSZ.Analysis.SectionTen
open StarExact QuotientDual InductionStep
open Moment Moment.Cycle.Stabilizer.FamilyBounds
open scoped Classical

variable {A : ClassicalGroup} (d : A.CoverData) {xs : DualPart}
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y]
  {t : A.G → X →L[ℂ] X} {r : A.G → Y →L[ℂ] Y} {w : SYD.Cycle}

set_option maxHeartbeats 1600000 in
/-- A continuous intertwining equivalence preserves an entire rank reading. -/
theorem ranked_equiv (e : X ≃L[ℂ] Y) (he : ∀ g x, e (t g x) = r g (e x)) (h : ranked d xs t w) : ranked d xs r w := by
  obtain ⟨F, hF, hread⟩ := h
  have ho : ∀ y, r 1 y = y := by
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← he, hF.one]
  have hm : ∀ g l y, r (g * l) y = r g (r l y) := by
    intro g l y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← he, hF.mul, he, he]
  let u : A.G →* (Y →L[ℂ] Y) :=
    ⟨⟨r, ContinuousLinearMap.ext ho⟩,
      fun g l ↦ ContinuousLinearMap.ext (hm g l)⟩
  obtain ⟨D0, hD0⟩ := hF.differential
  obtain ⟨B, hB⟩ := equiv_differential D0 e he
  let p : X →ₗ[ℂ] Y := e.toContinuousLinearMap.toLinearMap
  have hb (a x) : p (F.act a x) = B.act a (p x) := by
    change e (F.act a x) = B.act a (e x)
    rw [← hD0]
    exact hB a x
  have hp : Function.Injective p := by
    intro x y hxy
    exact e.injective hxy
  have hrev (g : A.G) (z : Y) :
      e.symm.toContinuousLinearMap (u g z) =
        hF.hom g (e.symm.toContinuousLinearMap z) := by
    change e.symm (r g z) = t g (e.symm z)
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  haveI := hF.good
  refine ⟨Layers.image F p B.act hb, ?_, ?_⟩
  · refine ⟨ho, hm, ⟨B, rfl⟩, ?_, ?_, ?_, ?_⟩
    · rintro n k _ ⟨x, hx, rfl⟩
      exact ⟨_, hF.stable n k x hx, he _ _⟩
    · intro n
      haveI := hF.finite n
      let S : Submodule ℂ Y := (Layers.image F p B.act hb).space n
      let f : ↥(F.space n) →ₗ[ℂ] ↥S :=
        (p.comp (F.space n).subtype).codRestrict S (fun x => by
          exact ⟨x.1, x.2, rfl⟩)
      change FiniteDimensional ℂ ↥S
      apply FiniteDimensional.of_surjective f
      rintro ⟨_, ⟨x, hx, rfl⟩⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    · intro y hy
      have hx := (FiniteOrbit.map (i := A.native.K.subtype) (σ := u)
        (ρ := hF.hom) e.symm.toContinuousLinearMap hrev hy)
      obtain ⟨n, hn⟩ := hF.exhaustive _ hx
      refine ⟨n, ⟨e.symm y, hn, ?_⟩⟩
      exact e.apply_symm_apply y
    · exact F.image_finite _ _ hb
  · exact BMSZ.AC.Rees.reads_image F p B.act hb hp hread

end BMSZ.Theory.LeviExtension

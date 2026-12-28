import CombUnipotent.Theory.WavefrontLayers
import CombUnipotent.Analysis.StarGenerationTransfer

/-! # Transporting good filtrations by a topological intertwiner -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace WavefrontRow

open Symplectic

variable {A : InductionStep.ClassicalGroup} (d : A.CoverData)
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {π : A.G →* (X →L[ℂ] X)} {ρ : A.G →* (Y →L[ℂ] Y)}
  {F : Layers A.V X}

/-- Existence of a good filtration with an isomorphic symbol module.
There is no boundedness, continuity of orbit maps or wavefront
hypothesis on either action. -/
theorem image_filtration
    (f : Layers.Good (A.native.paths d.finite) A.native.K.subtype π F)
    (e : X ≃L[ℂ] Y) (he : ∀ g x, e (π g x) = ρ g (e x)) :
    ∃ M : Layers A.V Y, Layers.Good (A.native.paths d.finite) A.native.K.subtype ρ M ∧
      Nonempty (F.Gr ≃ₗ[Poly A.V] M.Gr) := by
  obtain ⟨a,ha⟩ := f.differential
  let b : Moment.Differential (A.native.paths d.finite) ρ :=
    { atLine := fun j ↦ e.toLinearEquiv.conj (a.atLine j)
      deriv := by
        intro j y L
        obtain ⟨x,rfl⟩ := e.surjective y
        simpa using a.descend_deriv e.toContinuousLinearMap he j x L }
  have hb (c x) : e.toLinearEquiv.toLinearMap (F.act c x) = b.act c (e.toLinearEquiv.toLinearMap x) := by
    rw [← ha]
    simp [Moment.Differential.act_apply,b]
  have := f.good
  refine ⟨F.image _ _ hb,?_,⟨LinearEquiv.ofBijective (F.maps _ _ hb).induced
    ⟨Layers.injective_image hb e.injective,F.onto_image _ _ hb⟩⟩⟩
  refine ⟨fun y ↦ by rw [map_one]; rfl,fun g l y ↦ by rw [map_mul]; rfl,
    ⟨b,rfl⟩,?_,?_,?_,F.image_finite _ _ hb⟩
  · rintro n k _ ⟨x,hx,rfl⟩
    exact ⟨_,f.stable n k x hx,he _ _⟩
  · intro n
    have := f.finite n
    change FiniteDimensional ℂ ((F.space n).map e.toLinearEquiv.toLinearMap)
    infer_instance
  · intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    have ht := finiteOrbit_reflect (p := e.toContinuousLinearMap)
      (t := ⇑π) (r := ⇑ρ) e.injective he hy
    obtain ⟨n,hn⟩ := f.exhaustive x ht
    exact ⟨n,x,hn,rfl⟩

end WavefrontRow
end BMSZ.Theory

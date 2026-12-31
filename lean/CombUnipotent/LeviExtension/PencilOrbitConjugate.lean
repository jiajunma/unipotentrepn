import CombUnipotent.LeviExtension.PencilOrbitNormalized
import CombUnipotent.Analysis.IntegralMarkOrbitClassify

/-! # The normalized pencil correction gives the required conjugator -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Jordan ClassicalSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {X Y : End ℂ V} (l : V ≃ₗ[ℂ] V)

/-- The normalized pencil correction gives the required conjugator. -/
theorem pencil_orbit_conjugate (hx : X ∈ Q.p) (hy : Y ∈ Q.p) (hl : ∀ v, Y (l v) = l (X v)) (hs : ∀ v, Q.S (l v) = l (Q.S v)) : ∃ i ∈ Q.complexK, i.conj X = Y := by
  obtain ⟨i, hi, hs', hb⟩ := pencil_orbit_normalized l hx hy hl hs
  refine ⟨i, Q.mem_complexK.mpr ⟨hb, hs'⟩, ?_⟩
  ext v
  change i (X (i.symm v)) = Y v
  rw [← hi (i.symm v), i.apply_symm_apply]

end BMSZ.Theory.LeviExtension.Effective

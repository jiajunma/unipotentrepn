import CombUnipotent.LeviExtension.GeometricConjugationPure
import CombUnipotent.LeviExtension.GeometricConjugationRegular
import CombUnipotent.LeviExtension.RegularPointPost
import CombUnipotent.LeviExtension.RegularPointPure
import CombUnipotent.LeviExtension.GeometricReadBaseChange

/-! # Read the geometric conjugate on a pure tensor with coefficient one -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular

variable {G V Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} (s : Cover G Q)
    [Field Ω] [Algebra ℂ Ω]

/-- Read the geometric conjugate on a pure tensor with coefficient one. -/
theorem geometric_conjugation_read (χ : CoverRing.ring s →ₐ[ℂ] Ω) (a : End ℂ V) (l : Dual ℂ (End ℂ V)) (hf : (fun g : G ↦ l ((s.rep g).conj a)) ∈ CoverRing.ring s) : read l (geometricConjugation s χ ((1 : Ω) ⊗ₜ[ℂ] a)) = χ ⟨(fun g : G ↦ l ((s.rep g).conj a)), hf⟩ := by
  have hv := geometric_conjugation_regular s a
  have hf' := hf
  let f : CoverRing.ring s :=
    ⟨fun g : G ↦ l ((s.rep g).conj a), hf'⟩
  have hpure :
      geometricConjugation s χ ((1 : Ω) ⊗ₜ[ℂ] a) =
        regularPointMap χ (End ℂ V)
          (fun g : G ↦ (s.rep g).conj.toLinearMap a) := by
    simpa using (geometric_conjugation_pure s χ (1 : Ω) a)
  have hkey :
      l.baseChange Ω (geometricConjugation s χ ((1 : Ω) ⊗ₜ[ℂ] a)) =
        χ f ⊗ₜ[ℂ] (1 : ℂ) := by
    calc
      l.baseChange Ω (geometricConjugation s χ ((1 : Ω) ⊗ₜ[ℂ] a)) =
          regularPointMap χ ℂ (fun g : G ↦ f.val g) := by
        rw [hpure]
        simpa [f] using (regular_point_post χ l hv).symm
      _ = χ f ⊗ₜ[ℂ] (1 : ℂ) := by
        simpa using (regular_point_pure χ f (1 : ℂ))
  let ι : Dual ℂ ℂ := LinearMap.id
  have hcomp : ι.comp l = l := by
    ext u
    simp [ι]
  have hbase :
      read ι (l.baseChange Ω (geometricConjugation s χ ((1 : Ω) ⊗ₜ[ℂ] a))) =
        read l (geometricConjugation s χ ((1 : Ω) ⊗ₜ[ℂ] a)) := by
    have hbc :
        read ι (l.baseChange Ω (geometricConjugation s χ ((1 : Ω) ⊗ₜ[ℂ] a))) =
          read (ι.comp l) (geometricConjugation s χ ((1 : Ω) ⊗ₜ[ℂ] a)) :=
      geometric_read_base_change l ι
        (geometricConjugation s χ ((1 : Ω) ⊗ₜ[ℂ] a))
    rw [hcomp] at hbc
    exact hbc
  have hreadpure : read ι (χ f ⊗ₜ[ℂ] (1 : ℂ)) = χ f := by
    rw [read_pure]
    simp [ι]
  have hff : f = ⟨fun g : G ↦ l ((s.rep g).conj a), hf⟩ := by
    apply Subtype.ext
    rfl
  calc
    read l (geometricConjugation s χ ((1 : Ω) ⊗ₜ[ℂ] a)) =
        read ι (l.baseChange Ω (geometricConjugation s χ ((1 : Ω) ⊗ₜ[ℂ] a))) := hbase.symm
    _ = read ι (χ f ⊗ₜ[ℂ] (1 : ℂ)) := by rw [hkey]
    _ = χ f := hreadpure
    _ = χ ⟨fun g : G ↦ l ((s.rep g).conj a), hf⟩ := by rw [hff]

end BMSZ.Theory.LeviExtension.CompactBase

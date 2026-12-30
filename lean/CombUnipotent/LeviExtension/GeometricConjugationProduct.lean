import CombUnipotent.LeviExtension.GeometricConjugationMultiply
import CombUnipotent.LeviExtension.RegularPointApply
import CombUnipotent.LeviExtension.RegularPointPost
import CombUnipotent.LeviExtension.RegularPointScalar
import CombUnipotent.LeviExtension.GeometricConjugation
import CombUnipotent.LeviExtension.RegularPost

/-! # Multiplicativity on regular functions follows by strengthened span induction -/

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

/-- Multiplicativity on regular functions follows by strengthened span induction. -/
theorem geometric_conjugation_product
    (χ : CoverRing.ring s →ₐ[ℂ] Ω) {u v : G → End ℂ V}
    (hu : u ∈ regular (CoverRing.ring s) (End ℂ V))
    (hv : v ∈ regular (CoverRing.ring s) (End ℂ V)) :
    regularPointMap χ (End ℂ V) (u * v) =
      regularPointMap χ (End ℂ V) u * regularPointMap χ (End ℂ V) v := by
  change u ∈ Submodule.span (CoverRing.ring s)
      (Set.range (Function.const G : End ℂ V → G → End ℂ V)) at hu
  have hspan :
      u ∈ regular (CoverRing.ring s) (End ℂ V) ∧
      u * v ∈ regular (CoverRing.ring s) (End ℂ V) ∧
      regularPointMap χ (End ℂ V) (u * v) =
        regularPointMap χ (End ℂ V) u * regularPointMap χ (End ℂ V) v := by
    induction hu using Submodule.span_induction with
    | mem f hf =>
        rcases hf with ⟨x, rfl⟩
        let Lx : End ℂ V →ₗ[ℂ] End ℂ V :=
          Algebra.lmul ℂ (End ℂ V) x
        have hprod : Function.const G x * v = fun g => Lx (v g) := by
          funext g
          change x * v g = Lx (v g)
          rfl
        have happly :
            regularPointMap χ (End ℂ V) (Function.const G x) =
              (1 : Ω) ⊗ₜ[ℂ] x :=
          regular_point_apply χ x
        refine ⟨?_, ?_, ?_⟩
        · apply Submodule.subset_span
          exact ⟨x, rfl⟩
        · rw [hprod]
          exact regular_post hv Lx
        · calc
            regularPointMap χ (End ℂ V) (Function.const G x * v) =
                regularPointMap χ (End ℂ V) (fun g => Lx (v g)) := by
              rw [hprod]
            _ = Lx.baseChange Ω (regularPointMap χ (End ℂ V) v) :=
              regular_point_post χ Lx hv
            _ = ((1 : Ω) ⊗ₜ[ℂ] x) * regularPointMap χ (End ℂ V) v := by
              simpa only [Lx] using
                (geometric_conjugation_multiply x
                  (regularPointMap χ (End ℂ V) v))
            _ = regularPointMap χ (End ℂ V) (Function.const G x) *
                regularPointMap χ (End ℂ V) v := by
              rw [happly]
    | zero =>
        refine ⟨zero_mem _, ?_, ?_⟩
        · rw [zero_mul]
          exact zero_mem _
        · simp only [zero_mul, map_zero]
    | add f g hf hg ihf ihg =>
        have hmul : (f + g) * v = f * v + g * v := by
          rw [add_mul]
        refine ⟨(regular (CoverRing.ring s) (End ℂ V)).add_mem ihf.1 ihg.1, ?_, ?_⟩
        · rw [hmul]
          exact (regular (CoverRing.ring s) (End ℂ V)).add_mem ihf.2.1 ihg.2.1
        · calc
            regularPointMap χ (End ℂ V) ((f + g) * v) =
                regularPointMap χ (End ℂ V) (f * v + g * v) := by
              rw [hmul]
            _ = regularPointMap χ (End ℂ V) (f * v) +
                regularPointMap χ (End ℂ V) (g * v) :=
              map_add (regularPointMap χ (End ℂ V)) (f * v) (g * v)
            _ = (regularPointMap χ (End ℂ V) f *
                  regularPointMap χ (End ℂ V) v) +
                regularPointMap χ (End ℂ V) g *
                  regularPointMap χ (End ℂ V) v := by
              rw [ihf.2.2, ihg.2.2]
            _ = (regularPointMap χ (End ℂ V) f +
                  regularPointMap χ (End ℂ V) g) *
                regularPointMap χ (End ℂ V) v := by
              rw [add_mul]
            _ = regularPointMap χ (End ℂ V) (f + g) *
                regularPointMap χ (End ℂ V) v := by
              rw [map_add]
    | smul a f hf ih =>
        have hsmul : (a • f) * v = a • (f * v) := by
          funext g
          change (a.val g • f g) * v g = a.val g • (f g * v g)
          exact smul_mul_assoc (a.val g) (f g) (v g)
        refine ⟨(regular (CoverRing.ring s) (End ℂ V)).smul_mem a ih.1, ?_, ?_⟩
        · rw [hsmul]
          exact (regular (CoverRing.ring s) (End ℂ V)).smul_mem a ih.2.1
        · calc
            regularPointMap χ (End ℂ V) ((a • f) * v) =
                regularPointMap χ (End ℂ V) (a • (f * v)) := by
              rw [hsmul]
            _ = χ a • regularPointMap χ (End ℂ V) (f * v) :=
              regular_point_scalar χ a ih.2.1
            _ = χ a • (regularPointMap χ (End ℂ V) f *
                regularPointMap χ (End ℂ V) v) := by
              rw [ih.2.2]
            _ = (χ a • regularPointMap χ (End ℂ V) f) *
                regularPointMap χ (End ℂ V) v := by
              rw [smul_mul_assoc]
            _ = regularPointMap χ (End ℂ V) (a • f) *
                regularPointMap χ (End ℂ V) v := by
              rw [← regular_point_scalar χ a ih.1]
  exact hspan.2.2

end BMSZ.Theory.LeviExtension.CompactBase

import CombUnipotent.Theory.WavefrontBoundaryDilation

/-! # The precise dimension exponent under square scaling -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℝ}

theorem frameDensity_scale (ht : 0 < t) (v : ι → orbitTangent C X) :
    frameDensity (scaleTransport C X (pow_pos ht 2).ne' ∘ v) =
      t ^ Fintype.card ι * frameDensity v := by
  have hm : frameMatrix (scaleTransport C X (pow_pos ht 2).ne' ∘ v) =
      t ^ 2 • frameMatrix v := by
    ext i j
    exact kirillov_scale (pow_pos ht 2).ne' _ _
  rw [frameDensity,hm,Matrix.det_smul,abs_mul,abs_of_pos (pow_pos (pow_pos ht 2) _),
    ← pow_mul,mul_comm 2, pow_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (pow_pos ht _).le,
    ← (scaleTransport C X (pow_pos ht 2).ne').finrank_eq,frameDensity,mul_div_assoc]

def scaledAd (C : ClassicalSpace V) (X : Module.End ℂ V) (g : C.realGroup) (ht : 0 < t) :
    orbitTangent C X ≃ₗ[ℝ] orbitTangent C (t ^ 2 • g.val.conj X) :=
  (adTransport g X).trans (scaleTransport C _ (pow_pos ht 2).ne')

theorem scaledAd_val (g : C.realGroup) (ht : 0 < t) (v : orbitTangent C X) :
    (scaledAd C X g ht v).val = t ^ 2 • adMatrix g v.val := rfl

theorem frameDensity_scaledAd (g : C.realGroup) (ht : 0 < t) (v : ι → orbitTangent C X) :
    frameDensity (scaledAd C X g ht ∘ v) = t ^ Fintype.card ι * frameDensity v :=
  (frameDensity_scale ht (fun i ↦ adTransport g X (v i))).trans
    (congrArg (fun a ↦ t ^ Fintype.card ι * a) (frameDensity_ad g v))

end BMSZ.Theory.WavefrontRow.Incidence.Germs

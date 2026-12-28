import CombUnipotent.Theory.WavefrontFrameTransport

/-! # Liouville densities of parameter derivatives -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def frameMatrix (v : ι → orbitTangent C X) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ kirillov C X (v i) (v j)

def frameDensity (v : ι → orbitTangent C X) : ℝ :=
  Real.sqrt |(frameMatrix v).det| / (2 * Real.pi) ^ (finrank ℝ (orbitTangent C X) / 2)

theorem frameDensity_nonneg (v : ι → orbitTangent C X) : 0 ≤ frameDensity v := by
  unfold frameDensity
  positivity

theorem frameDensity_basis (b : Basis ι ℝ (orbitTangent C X)) :
    frameDensity (⇑b) = liouville C X b := by
  have h : frameMatrix (⇑b) = LinearMap.BilinForm.toMatrix b (kirillov C X) := by
    ext i j
    rw [BilinForm.toMatrix_apply]
    rfl
  rw [frameDensity,h,liouville]

theorem frameDensity_transport (k : C.compactGroup) (v : ι → orbitTangent C X) :
    frameDensity (fun i ↦ orbitTransport k X (v i)) = frameDensity v := by
  have h : frameMatrix (fun i ↦ orbitTransport k X (v i)) = frameMatrix v := by
    ext i j
    exact kirillov_transport k X _ _
  rw [frameDensity,h,← (orbitTransport k X).finrank_eq,frameDensity]

end BMSZ.Theory.WavefrontRow.Incidence.Germs

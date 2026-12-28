import CombUnipotent.Theory.WavefrontLocalKProjection

/-! # The left logarithmic velocity of a compact family -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

variable (hp : Isotropic C P)
  {k : realRadical C P → C.compactGroup}
  (hg : ContDiff ℝ 1 (fun t ↦ compactMatrix (k t)))

def asRealK : C.compactGroup →* C.realGroup where
  toFun g := ⟨g.val,g.prop.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem asRealK_matrix (g : C.compactGroup) :
    groupMatrix (asRealK g) = compactMatrix g := rfl

theorem compactMatrix_left_cancel (g : C.compactGroup) (x : Chart V) :
    matrixMul (compactMatrix g) (matrixMul (compactMatrix g⁻¹) x) = x := by
  obtain ⟨X,rfl⟩ := chart.surjective x
  rw [compactMatrix,compactMatrix,matrixMul_apply,matrixMul_apply]
  apply congrArg chart
  ext v
  exact g.val.apply_symm_apply _

def compactDifferential (k : realRadical C P → C.compactGroup) (x : realRadical C P) :
    realRadical C P →L[ℝ] Chart V :=
  (matrixBilinear (compactMatrix (k x)⁻¹)).comp (fderiv ℝ (fun t ↦ compactMatrix (k t)) x)

theorem compactDifferential_at (x v : realRadical C P) :
    fderiv ℝ (fun t ↦ compactMatrix (k t)) x v =
      matrixMul (compactMatrix (k x)) (compactDifferential k x v) :=
  (compactMatrix_left_cancel _ _).symm

include hg

theorem compactDifferential_real (x v : realRadical C P) :
    compactDifferential k x v ∈ realLie C := by
  let g (t : realRadical C P) := asRealK ((k x)⁻¹ * k t)
  let L := matrixBilinear (compactMatrix (k x)⁻¹)
  have he : (fun t ↦ groupMatrix (g t)) = L ∘ (fun t ↦ compactMatrix (k t)) :=
    funext fun _ ↦ compactMatrix_mul _ _
  have h : ContDiff ℝ 1 (fun t ↦ groupMatrix (g t)) := he.symm ▸ L.contDiff.comp hg
  have hx : g x = 1 := by simp only [g,inv_mul_cancel,map_one]
  have ha := groupVelocity_real h hx v
  rw [he,(L.hasFDerivAt.comp x (hg.differentiable one_ne_zero x).hasFDerivAt).fderiv] at ha
  exact ha

theorem compactDifferential_continuous : Continuous (compactDifferential k) := by
  have hi : ContDiff ℝ 1 (fun t ↦ compactMatrix (k t)⁻¹) :=
    groupInverse_contDiff (g := fun t ↦ asRealK (k t)) hg
  exact (matrixBilinear.continuous.comp hi.continuous).clm_comp
    (hg.continuous_fderiv one_ne_zero)

end BMSZ.Theory.WavefrontRow.Incidence.Germs

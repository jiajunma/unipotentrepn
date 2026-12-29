import CombUnipotent.Analysis.NativeRallisDilationEntries

/-! # Nonnegative compact-finite matrix functions -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open RootDensity Symplectic StarExact StarExact.Dilation QuotientDual
open Filter Topology MeasureTheory
open scoped Classical


attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv

variable {R : ClassicalGroup}
open StarExact.IntegralTests Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open OpenCell OpenCell.Compact Family Theory.GoodIntegral
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds

open Theory Theory.SiegelLength Theory.SiegelSeed
open scoped Matrix
namespace DilationCoordinates

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {ι : Type} [Fintype ι] [DecidableEq ι]

open OscillatorChoice.Rallis
open Tube (FiniteFunction)

open scoped ComplexConjugate

omit [DecidableEq ι] in
theorem product_finite {K : Type} [Group K] [TopologicalSpace K] {M N : K → Matrix ι ι ℂ}
    (hM : ∀ i j, FiniteFunction fun x ↦ M x i j)
    (hN : ∀ i j, FiniteFunction fun x ↦ N x i j) (i j) :
    FiniteFunction fun x ↦ (M x * N x) i j := by
  simp only [Matrix.mul_apply]
  exact Tube.FiniteFunction.sum _ _ fun l ↦ (hM i l).mul (hN l j)

def square (M : Matrix ι ι ℂ) : ℝ := ∑ a : ι × ι, ‖M a.1 a.2‖ ^ 2

omit [DecidableEq ι] in
theorem square_nonneg (M : Matrix ι ι ℂ) : 0 ≤ square M :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

omit [DecidableEq ι] in
theorem square_zero (M : Matrix ι ι ℂ) : square M = 0 ↔ M = 0 := by
  constructor
  · intro h
    have he := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ ↦ sq_nonneg ‖M a.1 a.2‖)).mp h
    exact Matrix.ext fun i j ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
      (he (i,j) (Finset.mem_univ _)))
  rintro rfl
  simp [square]

omit [DecidableEq ι] in
theorem square_finite {K : Type} [Group K] [TopologicalSpace K] {M : K → Matrix ι ι ℂ}
    (hM : ∀ i j, FiniteFunction fun x ↦ M x i j) :
    FiniteFunction fun x ↦ (square (M x) : ℂ) := by
  simp only [square,Complex.ofReal_sum,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  exact Tube.FiniteFunction.sum _ _ fun a ↦
    (hM a.1 a.2).mul (hM a.1 a.2).conjugate

variable (e : (ι → ℂ) ≃ₗ[ℂ] u.frame.native.X)

theorem reverse_finite (i j : ι) :
    FiniteFunction fun z : R.native.K ↦ bottom e z.val⁻¹ i j := by
  constructor
  · have hc := (bottom_cont e).comp (continuous_inv (G := R.native.K))
    simp only [Function.comp_def,Subgroup.coe_inv] at hc
    exact hc.matrix_elem i j
  let f := (LinearMap.proj i).comp (graph e).bottom
  let l : R.V →ₗ[ℂ] (R.native.K → ℂ) :=
    LinearMap.pi fun x ↦ f.comp (rep R x.val).val.toLinearMap
  refine ⟨l.range,Module.Finite.range _,fun z ↦ ?_⟩
  refine ⟨(rep R z.val).val (e (Pi.single j 1)).val,?_⟩
  funext x
  change _ = bottom e (x*z).val⁻¹ i j
  unfold bottom
  rw [SiegelGraph.Frame.entry,inv_inv,Subgroup.coe_mul,map_mul]
  rfl

end DilationCoordinates
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange

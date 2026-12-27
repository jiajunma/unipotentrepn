import CombUnipotent.Analysis.OpenCellInductionRapid

/-!
# The two commuting actions and section evaluations

All transformation laws below are pointwise laws for sections. They
imply equivariance on the full completed tensor product. The compact
realization is recovered by restricting the argument y of a section.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open MeasureTheory Frechet

variable {G H Y E F W : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E}

/-- Y is the evaluation space before taking the compact picture.
The larger group H acts on the right. The base space W already carries
the transformation law for the stabilizer of the open cell. -/
structure Model (H Y F W : Type*) [Group H]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
    (χ : G →* ℂ) (ρ : G → E →L[ℂ] E) where
  a : G → Y → Y
  b : H → Y → Y
  commute : ∀ g k y, a g (b k y) = b k (a g y)
  δ : G →* (W →L[ℂ] W)
  R : H →* (W →L[ℂ] W)
  L : H →* (F →L[ℂ] F)
  fib : Fibers δ a (fun g ↦ χ g • ρ g)
  value : F → Y → ℂ
  rightW : ∀ k y w, fib.ev y (R k w) = fib.ev (b k y) w
  rightF : ∀ k y f, value (L k f) y = value f (b k y)
  elementary : E →ₗ[ℂ] F →ₗ[ℂ] W
  pure : ∀ x f y, fib.ev y (elementary x f) = value f y • x

namespace Model

variable (M : Model H Y F W χ ρ)

theorem commuting (k g w) : M.δ g (M.R k w) = M.R k (M.δ g w) := by
  apply M.fib.separate
  intro y
  rw [M.rightW,M.fib.action,M.fib.action,M.rightW,M.commute]

def target := right M.δ M.R M.commuting

def source : H →* (CompletedTensor E F →L[ℂ] CompletedTensor E F) where
  toFun k := CompletedTensor.map (ContinuousLinearMap.id ℂ E) (M.L k)
  map_one' := by rw [map_one]; exact CompletedTensor.map_id
  map_mul' g k := by
    rw [map_mul]
    exact CompletedTensor.map_comp (ContinuousLinearMap.id ℂ E) (M.L g)
      (ContinuousLinearMap.id ℂ E) (M.L k)

@[simp] theorem source_pure (k : H) (x f) :
    M.source k (pureTensor x f) = pureTensor x (M.L k f) :=
  CompletedTensor.map_pure _ _ _ _

variable [T2Space W] {ι : CompletedTensor E F →L[ℂ] W}
  (hι : ∀ x f, ι (pureTensor x f) = M.elementary x f)

include hι in
theorem intertwine (k : H) (z : CompletedTensor E F) : ι (M.source k z) = M.R k (ι z) := by
  have h : ι.comp (M.source k) = (M.R k).comp ι := by
    apply CompletedTensor.ext
    intro x f
    simp only [ContinuousLinearMap.comp_apply,source_pure,hι]
    apply M.fib.separate
    intro y
    rw [M.rightW,M.pure,M.pure,M.rightF]
  exact congrArg (fun T : CompletedTensor E F →L[ℂ] W ↦ T z) h

omit [T2Space W] in
theorem elementary_eval (x f y g) :
    M.fib.ev y (M.δ g (M.elementary x f)) = (χ g * M.value f (M.a g y)) • ρ g x := by
  rw [M.fib.action,M.pure]
  change χ g • ρ g (M.value f (M.a g y) • x) = _
  rw [map_smul,smul_smul]

variable [MeasurableSpace G] {μ : Measure G} [MeasurableMul G] [μ.IsMulLeftInvariant]
  [SigmaFinite μ] [PolynormableSpace ℂ W] [CompleteSpace W]
  (c : Control μ (fun g ↦ (M.δ g).comp ι))

include hι in
theorem equivariant (k : H) (z : CompletedTensor E F) :
    xi c (M.source k z) = M.target k (xi c z) :=
  xi_equivariant c M.source M.R M.commuting (M.intertwine hι) k z

include hι in
theorem integral_formula (x f y) :
    Represents μ (fun g ↦ (χ g * M.value f (M.a g y)) • ρ g x)
      (M.fib.ev y (xi c (pureTensor x f)).val) := by
  have h := (c.represents (pureTensor x f)).map (M.fib.ev y)
  simp only [Function.comp_def,ContinuousLinearMap.comp_apply,hι,M.elementary_eval] at h
  exact h

end Model
end BMSZ.Analysis.OpenCell.Induction

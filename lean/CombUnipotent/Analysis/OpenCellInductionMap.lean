import CombUnipotent.Analysis.OpenCellInductionModel

/-!
# The open surjection on the completed smooth tensor product

The only tensor identification concerns the vector-valued Schwartz
model and is checked on pure tensors. The induced space itself is the
closed subspace of the ambient smooth model fixed by the normalized
left action.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open MeasureTheory Frechet

variable {G H Y E F W : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Model H Y F W χ ρ}
  [MeasurableSpace G] {μ : Measure G}

/-- A continuous realization and the estimates needed for averaging. -/
structure Extension (μ : Measure G) (M : Model H Y F W χ ρ) where
  ι : CompletedTensor E F →L[ℂ] W
  pure : ∀ x f, ι (pureTensor x f) = M.elementary x f
  bound : Control μ (fun g ↦ (M.δ g).comp ι)

/-- The external kernel theorem and the continuous multiplication law for
a scalar cutoff in the vector-valued Schwartz space. -/
structure Schwartz (M : Model H Y F W χ ρ) (κ : Y → ℝ)
    (P : Type*) [AddCommGroup P] [Module ℂ P] [TopologicalSpace P] where
  e : CompletedTensor E F ≃L[ℂ] P
  sections : P →L[ℂ] W
  pure : ∀ x f, sections (e (pureTensor x f)) = M.elementary x f
  mul : fixed M.δ →L[ℂ] P
  eval : ∀ w y, M.fib.ev y (sections (mul w)) = (κ y : ℂ) • M.fib.ev y w.val

variable [T2Space W] [CompleteSpace W] [PolynormableSpace ℂ W]

theorem extension_of_rapid [TopologicalSpace G] [OpensMeasurableSpace G]
    [SecondCountableTopology G] [TopologicalSpace.PseudoMetrizableSpace W]
    [UniformContinuousConstSMul ℂ W] (R : Rapid μ M.δ M.elementary)
    (hc : ∀ w, Continuous (fun g ↦ M.δ g w)) : Nonempty (Extension μ M) := by
  obtain ⟨ι,hι,hm⟩ := R.controlled hc
  exact ⟨⟨ι,hι,hm⟩⟩

namespace Extension

variable (d : Extension μ M)
  {P : Type*} [AddCommGroup P] [Module ℂ P] [TopologicalSpace P] {κ : Y → ℝ}

def multiplier (S : Schwartz M κ P) : Multiplier M.fib d.ι κ P where
  e := S.e
  sections := S.sections
  restrict z := by
    have he : S.sections.comp S.e.toContinuousLinearMap = d.ι :=
      CompletedTensor.ext _ _ (fun x f ↦ (S.pure x f).trans (d.pure x f).symm)
    exact congrArg (fun T : CompletedTensor E F →L[ℂ] W ↦ T z) he
  mul := S.mul
  eval := S.eval

variable [MeasurableMul G] [μ.IsMulLeftInvariant] [SigmaFinite μ]

def map : CompletedTensor E F →L[ℂ] fixed M.δ := xi d.bound

theorem equivariant (k : H) (z : CompletedTensor E F) :
    d.map (M.source k z) = M.target k (d.map z) :=
  M.equivariant d.pure d.bound k z

theorem formula (x : E) (f : F) (y : Y) :
    Represents μ (fun g ↦ (χ g * M.value f (M.a g y)) • ρ g x)
      (M.fib.ev y (d.map (pureTensor x f)).val) :=
  M.integral_formula d.pure d.bound x f y

theorem open_surjective [T2Space E] (S : Schwartz M κ P)
    (hn : ∀ y, (∫ g, κ (M.a g y) ∂μ) = 1) :
    IsOpenMap d.map ∧ Function.Surjective d.map ∧
      ∃ s : fixed M.δ →L[ℂ] CompletedTensor E F, ∀ z, d.map (s z) = z := by
  have h := (d.multiplier S).open_surjective d.bound hn
  exact ⟨h.1,h.2,(d.multiplier S).lift,(d.multiplier S).right_inverse d.bound hn⟩

/-- The cutoff lives on the quotient by the stabilizer. Its pullback
to the evaluation space need not have compact support there. -/
theorem open_of_normalization [T2Space E]
    {Y₀ : Type*} (pr : Y → Y₀) (a₀ : G → Y₀ → Y₀)
    (ha : ∀ g y, pr (M.a g y) = a₀ g (pr y))
    (hm : ∀ g k y, a₀ k (a₀ g y) = a₀ (g*k) y)
    {b : Y₀ → ℝ} (hv : ∀ y, 0 < volumeAt μ a₀ b y)
    (S : Schwartz M (cutoff μ a₀ b ∘ pr) P) :
    IsOpenMap d.map ∧ Function.Surjective d.map := by
  have hn (y : Y) : (∫ g, (cutoff μ a₀ b ∘ pr) (M.a g y) ∂μ) = 1 := by
    simp only [Function.comp_apply,ha]
    exact cutoff_normalized hm hv (pr y)
  have h := d.open_surjective S hn
  exact ⟨h.1,h.2.1⟩

end Extension
end BMSZ.Analysis.OpenCell.Induction

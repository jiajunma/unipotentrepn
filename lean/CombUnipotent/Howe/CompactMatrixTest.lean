import CombUnipotent.Howe.CompactSourceSplit
import CombUnipotent.Analysis.ThetaCompare

/-!
# Detecting a compact tensor by matrix tests

Finite-dimensional interpolation in the actual contragredient
realizes every first-factor coordinate. Testing its second factor
against the conjugate Schwartz functions separates all tensors.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory Symplectic Heisenberg QuotientDual StarExact.Decay
open scoped Classical ComplexConjugate
open BMSZ.Howe.CompactSource
attribute [local instance] Two.model_poly CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient StarExact.full_t2 StarExact.full_smul

namespace SchrödingerPair
variable {S A : ClassicalGroup} {E : Type} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] {π : A.G →* (E →L[ℂ] E)}
variable (P : SchrödingerPair S A)

local instance (n : ℕ) : UniformContinuousConstSMul ℂ (Model n) :=
  ⟨fun c ↦ (c • ContinuousLinearMap.id ℂ (Model n)).uniformContinuous⟩

def waveTest (u : Model P.dim) : Model P.dim →L[ℂ] ℂ :=
  ⟨(P.ω.coeff 1).flip u,by
    change Continuous fun w ↦ Heisenberg.pairing ((P.ω.atPoint 1).op w) (bar u)
    simp only [P.ω.one,pairing_wave]
    exact continuous_const.inner wave_cont⟩

theorem wave_eval (w u : Model P.dim) : P.waveTest u w = Heisenberg.pairing w (bar u) := by
  change Heisenberg.pairing ((P.ω.atPoint 1).op w) (bar u) = _
  rw [P.ω.one]

theorem wave_separates (w : Model P.dim) (h : ∀ u, P.waveTest u w = 0) : w = 0 := by
  have ht := h (bar w)
  rw [wave_eval,bar_bar,pairing_wave,inner_self_eq_zero] at ht
  exact wave_injective (ht.trans (map_zero _).symm)

variable [PolynormableSpace ℂ E] [T2Space E] [FiniteDimensional ℂ E]
  {ι : Type} [Fintype ι] (b : Module.Basis ι ℂ E)

def matrixTest (i : ι) (u : Model P.dim) : CompletedTensor E (Model P.dim) →L[ℂ] ℂ :=
  (P.waveTest u).comp (atIndex b i)

omit [Fintype ι] in
theorem test_pure (i : ι) (u : Model P.dim) (k : A.G) (x : E) (w : Model P.dim) :
    P.matrixTest b i u (P.diagonalSource π k (pureTensor x w)) =
      b.repr (π k x) i * P.ω.coeff (1,k) w u := by
  rw [diagonal_pure,matrixTest,ContinuousLinearMap.comp_apply,index_pure,map_smul,wave_eval]
  rfl

theorem test_separates (z : CompletedTensor E (Model P.dim))
    (h : ∀ i u, P.matrixTest b i u z = 0) : z = 0 := by
  apply expansion_injective b
  intro i
  rw [map_zero]
  exact P.wave_separates _ (h i)

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

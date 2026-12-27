import CombUnipotent.Theory.GoodDifferentialGenerator

/-! # The enveloping algebra action on the completed tensor -/

noncomputable section

namespace BMSZ.Theory.GoodDifferential
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD

variable {S : Stage} {U : Type} [AddCommGroup U] [Module ℂ U] [UniformSpace U]
  [IsUniformAddGroup U] [PolynormableSpace ℂ U] [FirstCountableTopology U]
  [CompleteSpace U] [T2Space U] {t : S.G →* (U →L[ℂ] U)}
  {w : S.R →ₐ[ℂ] Module.End ℂ U} (e : InductionStep.Compatible S.dirs t w)
  (E : Type) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

open Analysis.OpenCell.Closure (right right_pure right_derivative)

def operator (a : S.R) : U →L[ℂ] U := ⟨w a,continuous e a⟩

def onTensor (a : S.R) := right E (operator e a)

theorem pure (a : S.R) (x : E) (y : U) :
    onTensor e E a (pureTensor x y) = pureTensor x (w a y) := right_pure _ _ _

theorem one : onTensor e E 1 = 1 := by
  apply CompletedTensor.ext
  intro x y
  rw [pure,map_one]
  rfl

theorem zero : onTensor e E 0 = 0 := by
  apply CompletedTensor.ext
  intro x y
  rw [pure,map_zero]
  exact map_zero (CompletedTensor.pure x)

theorem add (a b : S.R) : onTensor e E (a+b) = onTensor e E a + onTensor e E b := by
  apply CompletedTensor.ext
  intro x y
  change _ = onTensor e E a (pureTensor x y) + onTensor e E b (pureTensor x y)
  rw [pure,pure,pure,map_add]
  exact map_add (CompletedTensor.pure x) _ _

theorem mul (a b : S.R) : onTensor e E (a*b) = (onTensor e E a).comp (onTensor e E b) := by
  apply CompletedTensor.ext
  intro x y
  rw [ContinuousLinearMap.comp_apply,pure,pure,pure,map_mul]
  rfl

theorem scalars (c : ℂ) : onTensor e E (algebraMap ℂ S.R c) =
    c • ContinuousLinearMap.id ℂ (CompletedTensor E U) := by
  apply CompletedTensor.ext
  intro x y
  rw [pure,w.commutes]
  exact map_smul (CompletedTensor.pure x) c y

def tensor : S.R →ₐ[ℂ] Module.End ℂ (CompletedTensor E U) where
  toFun a := (onTensor e E a).toLinearMap
  map_one' := by rw [one]; rfl
  map_zero' := by rw [zero]; rfl
  map_add' a b := by rw [add]; rfl
  map_mul' a b := by rw [mul]; rfl
  commutes' c := by rw [scalars]; rfl

variable [IsTopologicalAddGroup E] [PolynormableSpace ℂ E]

theorem derivative {τ : S.G →* (CompletedTensor E U →L[ℂ] CompletedTensor E U)}
    (h : ∀ g, τ g = right E (t g)) : InductionStep.Compatible S.dirs τ (tensor e E) := by
  intro a z L
  simp only [h]
  exact right_derivative (T := fun r ↦ t (S.dirs.curve a r)) (R := fun _ ↦ operator e a)
    0 (e a) z L

end BMSZ.Theory.GoodDifferential

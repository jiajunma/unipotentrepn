import CombUnipotent.Theory.WavefrontColumnTranslations
import CombUnipotent.Theory.SectionMultiplier
import CombUnipotent.Theory.SectionCosets
import CombUnipotent.Theory.GoodIntegralSupportWord

/-! # Compactly supported smooth functions on a group -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open GoodIntegral.Directional GoodIntegral.Directional.Schwartz
open Filter Topology MeasureTheory BoundedContinuousFunction
open scoped Classical ContDiff

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
open SmoothInduction

/-- All orders of invariant differentiation along the one-parameter subgroups. -/
def Jets (f : G → ℂ) : Prop :=
  ∀ n, Extension.order {d | Direction d} f n

theorem Jets.continuous {f : G → ℂ} (hf : Jets f) : Continuous f := hf 0

theorem Jets.const (a : ℂ) : Jets (fun _ : G ↦ a) := by
  rintro (_ | n)
  · exact continuous_const
  exact ⟨continuous_const,fun _ _ ↦ ⟨_,order_zero _ n,fun _ ↦ hasDerivAt_const _ _⟩⟩

theorem Jets.mul {f g : G → ℂ} (hf : Jets f) (hg : Jets g) :
    Jets (fun a ↦ f a * g a) :=
  fun n ↦ order_times (fun _ hd ↦ Direction.zero hd) (hf n) (hg n)

theorem Jets.restrict {f : G → ℂ} (hf : Jets f) {i : H →* G} (hi : Continuous i) :
    Jets (f ∘ i) :=
  fun n ↦ order_pull (hf n) i hi (fun _ hd ↦ Direction.map i hi hd)

theorem Jets.character {δ : G →* ℂ} (hc : Continuous δ) : Jets δ := by
  intro n
  induction n with
  | zero => exact hc
  | succ n ih =>
    refine ⟨hc,fun d hd ↦ ?_⟩
    have hs := ((line_regular hc hd).differentiable (by simp) 0).hasDerivAt
    refine ⟨_,order_times (fun _ hd ↦ Direction.zero hd) ih
      (Jets.const (deriv (δ ∘ d) 0) n),fun x ↦ ?_⟩
    simpa only [Function.comp_def,map_mul] using hs.const_mul (δ x)

variable (G) in
def testFunctions : Submodule ℂ (G → ℂ) where
  carrier := {f | HasCompactSupport f ∧ Jets f}
  zero_mem' := ⟨HasCompactSupport.zero,Jets.const 0⟩
  add_mem' := fun hf hg ↦
    ⟨hf.1.add hg.1,fun n ↦ order_plus (hf.2 n) (hg.2 n)⟩
  smul_mem' := fun a _ hf ↦ ⟨hf.1.smul_left,(Jets.const a).mul hf.2⟩

/-- Data of one character theory with its test space fixed. -/
structure ClassicalTests (G : Type) [Group G] [TopologicalSpace G] where
  cw : Set (Action G)
  trace : Action G → (testFunctions G →ₗ[ℂ] ℂ)

def ClassicalTests.space (D : ClassicalTests G) : CharacterSpace G :=
  ⟨testFunctions G,D.cw,D.trace⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column

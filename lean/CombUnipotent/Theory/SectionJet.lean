import CombUnipotent.Theory.SectionContinuity
import CombUnipotent.Analysis.OpenCellCompactExtensionSmooth

/-! # Weak smoothness of vector-valued sections under restriction and a component character -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.QuotientDual Analysis.OpenCell Filter Topology
open InducedUnitary MeasureTheory

namespace SmoothInduction
variable {G H M L : Type} [Group G] [Group H] [Group M] [Group L]
open Analysis.OpenCell.Compact.Extension (order)

variable [TopologicalSpace G] [TopologicalSpace H]
    {E F : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    {Z : Set (ℝ → G)} {D : Set (ℝ → H)}

/-- Test invariant derivatives of every order against the continuous
linear functionals on the inducing space. -/
def Smooth (Z : Set (ℝ → G)) (f : G → E) : Prop :=
  ∀ l : E →L[ℂ] ℂ, ∀ n, order Z (l ∘ f) n

theorem Smooth.comp {f : G → E} (hf : Smooth Z f) (A : E →L[ℂ] F) :
    Smooth Z (A ∘ f) :=
  fun l n ↦ hf (l.comp A) n

theorem order_pull {f : G → ℂ} {n : ℕ} (hf : order Z f n) (u : H →* G)
    (hu : Continuous u) (hd : ∀ d ∈ D, (u ∘ d) ∈ Z) : order D (f ∘ u) n := by
  induction n generalizing f with
  | zero => exact Continuous.comp hf hu
  | succ n ih =>
    refine ⟨hf.1.comp hu,fun d h ↦ ?_⟩
    obtain ⟨g,hg,he⟩ := hf.2 _ (hd d h)
    refine ⟨g ∘ u,ih hg,fun a ↦ ?_⟩
    simpa only [Function.comp_def,map_mul] using he (u a)

theorem Smooth.pull {f : G → E} (hf : Smooth Z f) (u : H →* G) (hu : Continuous u)
    (hd : ∀ d ∈ D, (u ∘ d) ∈ Z) : Smooth D (f ∘ u) :=
  fun l n ↦ order_pull (hf l n) u hu hd

theorem order_character {f : G → ℂ} {n : ℕ} (hf : order Z f n) (δ : G →* ℂ)
    (hc : Continuous δ) (hd : ∀ d ∈ Z, ∀ t, δ (d t) = 1) :
    order Z (fun a ↦ δ a * f a) n := by
  induction n generalizing f with
  | zero => exact hc.mul hf
  | succ n ih =>
    refine ⟨hc.mul hf.1,fun d h ↦ ?_⟩
    obtain ⟨g,hg,he⟩ := hf.2 _ h
    refine ⟨_,ih hg,fun a ↦ ?_⟩
    simpa only [map_mul,hd d h,mul_one] using (he a).const_mul (δ a)

theorem Smooth.character [ContinuousSMul ℂ E] {f : G → E} (hf : Smooth Z f)
    (δ : G →* ℂ) (hc : Continuous δ) (hd : ∀ d ∈ Z, ∀ t, δ (d t) = 1) :
    Smooth Z (fun a ↦ δ a • f a) := by
  intro l n
  simpa only [Function.comp_def,map_smul,smul_eq_mul] using
    order_character (hf l n) δ hc hd

end SmoothInduction

end BMSZ.Theory

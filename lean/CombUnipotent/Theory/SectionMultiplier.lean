import CombUnipotent.Theory.SectionFull

/-! # Multiplication of weakly smooth sections by smooth scalar functions -/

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
open Analysis.OpenCell.Compact.Extension (order)

namespace SmoothInduction
variable {G H M L : Type} [Group G] [Group H] [Group M] [Group L]
    [TopologicalSpace G] {Z : Set (ℝ → G)}
    {f g : G → ℂ} {n : ℕ}

theorem order_lower (h : order Z f (n+1)) : order Z f n := by
  induction n generalizing f with
  | zero => exact h.1
  | succ n ih =>
    refine ⟨h.1,fun d hd ↦ ?_⟩
    obtain ⟨f,hf,hg⟩ := h.2 d hd
    exact ⟨f,ih hf,hg⟩

theorem order_plus (hf : order Z f n) (hg : order Z g n) :
    order Z (fun a ↦ f a + g a) n := by
  induction n generalizing f g with
  | zero => exact Continuous.add hf hg
  | succ n ih =>
    refine ⟨hf.1.add hg.1,fun d hd ↦ ?_⟩
    obtain ⟨u,hu,eu⟩ := hf.2 d hd
    obtain ⟨v,hv,ev⟩ := hg.2 d hd
    exact ⟨_,ih hu hv,fun a ↦ (eu a).add (ev a)⟩

theorem order_times (h₀ : ∀ d ∈ Z, d 0 = 1) (hf : order Z f n) (hg : order Z g n) :
    order Z (fun a ↦ f a * g a) n := by
  induction n generalizing f g with
  | zero => exact Continuous.mul hf hg
  | succ n ih =>
    refine ⟨hf.1.mul hg.1,fun d hd ↦ ?_⟩
    obtain ⟨u,hu,eu⟩ := hf.2 d hd
    obtain ⟨v,hv,ev⟩ := hg.2 d hd
    refine ⟨_,order_plus (ih hu (order_lower hg)) (ih (order_lower hf) hv),fun a ↦ ?_⟩
    simpa only [h₀ d hd,mul_one] using! (eu a).mul (ev a)

theorem Smooth.times {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    {u : G → E} (h : Smooth Z u) (h₀ : ∀ d ∈ Z, d 0 = 1) (hf : Smooth Z f) :
    Smooth Z (fun a ↦ f a • u a) := by
  intro l n
  simpa only [Function.comp_def, map_smul, smul_eq_mul, ContinuousLinearMap.id_apply]
    using order_times h₀ (hf (ContinuousLinearMap.id ℂ ℂ) n) (h l n)

end SmoothInduction

end BMSZ.Theory

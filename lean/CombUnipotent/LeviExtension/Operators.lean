import CombUnipotent.LeviExtension.Product

/-! # The derivative of a Levi extension has filtration degree zero -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.SectionTen.HarishChandra Analysis.StarExact.Decay
open GoodIntegral.Generation GoodOscillator
open scoped Classical

variable {S : ClassicalGroup} {d : S.CoverData} {E : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {H L : Type} [Group H] [Group L]
  {p : S.G × H →* L} {τ : L →* (E →L[ℂ] E)}

open Analysis.QuotientDual

variable {F : Layers S.V E} {V I : Type} [AddCommGroup V] [Module ℂ V]
  {P : Paths V H I} [PolynormableSpace ℂ E] [T2Space E]
  (hf : Layers.Good (S.native.paths d.finite) S.native.K.subtype (restriction p τ) F)
  (ht : Invariant (restriction p τ) F)
  (B : Differential P (linearAction p τ))

include hf ht

theorem line_preserves (j : I) (n : ℕ) :
    ∀ x ∈ F.space n, B.atLine j x ∈ F.space n := by
  have := hf.finite n
  exact B.stable (F.space n).isClosed_of_finiteDimensional
    (fun b ↦ linear_preserves ht b n) j

theorem derivative_preserves [Fintype I] (a : Coordinate V) (n : ℕ) :
    ∀ x ∈ F.space n, B.act a x ∈ F.space n := by
  intro x hx
  rw [Differential.act_apply]
  exact (F.space n).sum_mem (fun j _ ↦
    (F.space n).smul_mem _ (line_preserves (d := d) hf ht B j n x hx))

theorem degree_one_zero [Fintype I] (a : Coordinate V) (n : ℕ) (x : F.space n) :
    F.term (n+1) ⟨B.act a x.val,F.mono (Nat.le_succ n)
      (derivative_preserves (d := d) hf ht B a n x.val x.prop)⟩ = 0 :=
  F.term_zero n _ (derivative_preserves (d := d) hf ht B a n x.val x.prop)

end BMSZ.Theory.LeviExtension

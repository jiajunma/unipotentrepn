import CombUnipotent.Analysis.IntegralTenActualDoubled
import CombUnipotent.Analysis.NativeRallisApplication

/-!
# The actual second integrals before passing to cycles

Each output is the second integral quotient with the restriction of the
large-group character. Its first input is already twisted on the other block.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open StarExact StarExact.IntegralTests MeasureTheory QuotientDual Topology
open Symplectic Heisenberg Symplectic.Two ActualMargins
open scoped Classical
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient
  StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [ContinuousSMul ℂ E]

open TensorIdentification

namespace Family
variable (F : Family A U R s xs q)

/-- A simultaneous choice of first and second integrals on the given rows. -/
abbrev Iterates (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V) (μ : ℝ) :=
  ∀ i, (F.d i).Integrals (F.γ i) π J μ

variable (Z : F.Iterates π J μ) (i : Cases s xs)

abbrev output :=
  weighted ((F.χ i).val.comp F.ι) ((Symplectic.target (F.d i).second).onQuotient (Z i).I.left)

variable (h : Setup s xs q)
  (hπ : ∀ x, Continuous fun g ↦ π g x)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)

include h hπ hb hμ

theorem iterates_exist : Nonempty (F.Iterates π J μ) := by
  refine ⟨fun k ↦ Classical.choice ?_⟩
  have e := F.split h (Submodule.zero_mem _) k
  exact ((F.d k).all_integrals (F.γ k) (F.phase k) (Margins.of_split e hμ) hπ hb).1

theorem integral_trace :
    ∃ X : Product (F.l i) (F.m i) ≃L[ℂ] Model (F.n i),
      Splits X (F.d i).ambient (F.d i).first (F.d i).second F.j F.ι ∧
      Trace.Represented X (F.χ i) (F.γ i) (Z i) R.dk R.native.K.subtype F.j F.ι
        (F.d i).ambient := by
  have e := F.split h (Submodule.zero_mem _) i
  have hz := ((F.d i).all_integrals (F.γ i) (F.phase i) (Margins.of_split e hμ) hπ hb).2 (Z i)
  have he : ∀ g, (F.γ i).val g = (F.χ i).val ((F.d i).j g) := by
    rw [F.left i]
    exact F.twist i
  have t := (F.d i).present (F.γ i) (Z i) (F.χ i) (F.phase i) e (F.simple i) he hz
  rwa [F.left i,F.right i] at t

theorem integral_test :
    ∃ (P : Pairing (F.space i) ((Z i).I.target.Right 1))
      (τ : R.G → (Z i).I.target.Right 1 →L[ℂ] (Z i).I.target.Right 1),
      CompactAverages R.dk R.native.K.subtype (F.action i) τ P ∧
      Presents A.dg (coefficients π J) P
        (F.action i ∘ F.j) (F.action i ∘ F.ι) (F.output Z i) := by
  obtain ⟨_,_,P,τ,ha,hp,_⟩ := F.integral_trace Z i h hπ hb hμ
  exact ⟨P,τ,ha,hp⟩

end Family
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

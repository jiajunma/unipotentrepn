import CombUnipotent.Analysis.NativeRallisDeckCases

/-! # All ordinary integral choices on the original and projected source -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open QuotientDual StarExact StarExact.Decay
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds
open BMSZ.Analysis.Positive Symplectic Heisenberg Symplectic.Two
open Moment.Cycle.Stabilizer.SquareRoot
open MeasureTheory
open BMSZ.Orbit BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

attribute [local instance] Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient StarExact.full_smul StarExact.full_t2

open BMSZ.Theory.GoodIntegral OscillatorChoice.Rallis Family Family.SiegelFactors

variable (P : SiegelProblem)
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H]
  {μ : ℝ} {π : P.A.G →* (E →L[ℂ] E)} {σ : P.A.G →* (H →L[ℂ] H)}
  {B : Pairing E H} (c : QuotientDual.Paired π σ B)

theorem count_sub {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [FirstCountableTopology X] (N : Submodule ℂ X) : FirstCountableTopology N :=
  TopologicalSpace.firstCountableTopology_induced _ X Subtype.val

attribute [local instance] count_sub

include c

theorem exact_iff (i : Cases P.s P.xs)
    (I : (P.family.d i).Integrals (P.family.γ i) π B μ)
    (J : (P.family.d i).Integrals (P.family.γ i) (action (sourceCover P) π) (pair π σ B) μ)
    (u v : MarkedCycle) :
    (P.family.d i).Exact (P.family.γ i) (P.family.C i) P.family.D I u v ↔
      (P.family.d i).Exact (P.family.γ i) (P.family.C i) P.family.D J u v := by
  have h₁ := first_reading _ (P.family.phase i) _ I J (test P i) c (P.family.C i) ⟨u,u,u⟩ u
  have h₂ := second_reading _ (P.family.phase i) _ I J (test P i) c P.family.D ⟨v,v,v⟩ v
  exact ⟨fun h ↦ ⟨h₁.mp h.first,h₂.mp h.second⟩,fun h ↦ ⟨h₁.mpr h.first,h₂.mpr h.second⟩⟩

variable [FirstCountableTopology E]
  (hs : ∀ x, Continuous fun g ↦ π g x)
  (hb : Bounded P.A.native.geometry P.A.sig.kind.mult μ P.A.native.profile π B)
  (hμ : -(kappa P.s P.xs.sum (P.q.1+P.q.2) : ℝ) - 1 < μ)

include hs hb hμ in
theorem outputs (v : MarkedCycle) :
    P.family.Outputs π B μ v ↔
      P.family.Outputs (action (sourceCover P) π) (pair π σ B) μ v := by
  have hs' (x : space π) : Continuous fun g ↦ action (sourceCover P) π g x :=
    (hs x.val).subtype_mk (fun g ↦ stable (sourceCover P) π g x.val x.prop)
  have hb' := bounded (σ := σ) (sourceCover P) hb
  have hm (i) := Margins.of_split (P.family.split P.setup (Submodule.zero_mem _) i) hμ
  constructor
  · intro h i
    obtain ⟨⟨I⟩,hi⟩ := h i
    obtain ⟨hJ,he⟩ := (P.family.d i).estimates (P.family.γ i) (P.family.phase i) (hm i) hs' hb'
    exact ⟨hJ,fun J ↦ ⟨he J,(exact_iff P c i I J _ _).mp (hi I).2⟩⟩
  intro h i
  obtain ⟨⟨J⟩,hj⟩ := h i
  obtain ⟨hI,he⟩ := (P.family.d i).estimates (P.family.γ i) (P.family.phase i) (hm i) hs hb
  exact ⟨hI,fun I ↦ ⟨he I,(exact_iff P c i I J _ _).mpr (hj J).2⟩⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck

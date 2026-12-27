import CombUnipotent.Analysis.HeisenbergDoubled

/-! # The same vacuum integral in both orders in Proposition 7.4 -/

noncomputable section
namespace BMSZ.Analysis.QuaternionicBoundary
open Heisenberg MeasureTheory Real Positive.Rallis

variable {G H K : Type*} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
  [MeasurableSpace G] [MeasurableSpace H] [BorelSpace G] [BorelSpace H]
  {dg : Measure G} {dh : Measure H} [SFinite dg] [SFinite dh] {C B : ℝ}
  (T : Cartan (n := 1) dg (middle.jacobian C))
  (U : Cartan (n := 1) dh (outside.jacobian B))
  (hC : 0 < C) (hB : 0 < B) (hT : Measurable T.coord) (hU : Measurable U.coord)

variable {W : Oscillator (G × H) 8}
  (D : Oscillator.CartanFrames K W 2 0 0 (T.coord ∘ Prod.fst) (U.coord ∘ Prod.snd))

include D in
omit [BorelSpace G] [BorelSpace H] [SFinite dg] [SFinite dh] in
theorem vacuum_product (S : W.Balanced) (h₁ : U.coord 1 = 0) (g : G) (h : H) :
    W.vacuum (g,h) * W.vacuum (g,1) = (oppositeTerm T U (g,h) : ℂ) := by
  rw [D.positive S,D.positive S]
  simp only [Function.comp_apply,h₁,Vacuum.rank_one,Pi.zero_apply,oppositeTerm,profile,
    Complex.ofReal_mul]

include D hC hB hT hU in
omit [BorelSpace G] [BorelSpace H] in
/-- Absolute divergence requires no assumption on the compact vacuum
character. The two-dimensional integrand includes the Haar measures. -/
theorem no_absolute (h₁ : U.coord 1 = 0) :
    ¬ Integrable (fun p : G × H ↦ W.vacuum p * W.vacuum (p.1,1)) (dg.prod dh) := by
  apply Vacuum.double_diverges T U hC hB hT hU (f := fun g h ↦ W.vacuum (g,h))
    (h := fun g ↦ W.vacuum (g,1)) (fun g h ↦ D.value (g,h))
  intro g
  simpa only [Function.comp_apply,h₁] using D.value (g,1)

include D hC hB hT hU in
omit [BorelSpace G] [BorelSpace H] in
theorem both_fail (S : W.Balanced) (h₁ : U.coord 1 = 0) :
    (∀ g, Integrable (fun h ↦ W.vacuum (g,h) * W.vacuum (g,1)) dh) ∧
    (∀ h, Integrable (fun g ↦ W.vacuum (g,h) * W.vacuum (g,1)) dg) ∧
    (¬ Integrable (fun g ↦ ∫ h, W.vacuum (g,h) * W.vacuum (g,1) ∂dh) dg) ∧
    (¬ Integrable (fun h ↦ ∫ g, W.vacuum (g,h) * W.vacuum (g,1) ∂dg) dh) := by
  simp_rw [vacuum_product T U D S h₁]
  have he (g : G) : (∫ h, oppositeTerm T U (g,h) ∂dh) = outer T U g := by
    exact integral_mul_const (secondTerm (T.coord g 0)) (firstTerm U (T.coord g 0))
  simp_rw [integral_complex_ofReal,he]
  refine ⟨fun g ↦ ?_,fun h ↦ (opposite_inner T U hC hT h).ofReal,?_,?_⟩
  · exact ((first_integrable U hB hU (T.coord g 0)).mul_const (secondTerm (T.coord g 0))).ofReal
  · intro hi
    exact second_diverges T U hC hB hT hU (by simpa using hi.re)
  · intro hi
    exact opposite_diverges T U hC hB hT hU hi.re

end BMSZ.Analysis.QuaternionicBoundary

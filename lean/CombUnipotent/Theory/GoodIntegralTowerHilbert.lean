import CombUnipotent.Theory.GoodIntegralHilbertFormula
import CombUnipotent.Theory.GoodIntegralTowerSamples

/-! # All Hilbert coefficients from integrations over compact sets -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open scoped InnerProductSpace
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
variable {T : Tower} {C : Charts T} {M : LiftPlan}
  {xs : DualPart} {s : Kind} {z : Signs} {a : T.A} {v : MarkedCycle}

namespace Representative
variable (R : Representative M C xs s z a v)

open TowerBounds

def windows : Set (List ℝ → (M.obj R.p).G → ℂ) :=
  {w | ∃ x y F, Process M R.p x y F ∧
    w = fun rs h ↦ (M.obj R.p).det h ^ R.e.val * F rs h}

theorem sample_span : Submodule.span ℂ R.recursive ≤ Samples xs.length R.windows := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,y,f,h,rfl⟩ ε he
  obtain ⟨F,hF⟩ := h.process
  obtain ⟨r,hr,hb⟩ := cutoff hF he
  refine ⟨_,Submodule.subset_span ⟨x,y,F,hF,rfl⟩,r,hr,fun rs hn hr g ↦ ?_⟩
  dsimp only
  rw [← mul_sub,norm_mul,norm_pow,
    show ‖(M.obj R.p).det g‖ = 1 from (FinalTwist.determinant (M.obj R.p)).unit g,
    one_pow,one_mul,← h.sound.2.2 g]
  exact hb rs hn hr g

theorem compact_integrals (x y : R.H) {ε : ℝ} (he : 0 < ε) :
    ∃ F ∈ Submodule.span ℂ R.windows, ∃ r : ℝ, 0 ≤ r ∧
      ∀ rs : List ℝ, rs.length = xs.length → (∀ t ∈ rs, r ≤ t) →
        ∀ g, ‖coeff R.unitaryAction x y g - F rs g‖ < ε := by
  obtain ⟨u,hu,hg⟩ := R.approximate x y (half_pos he)
  obtain ⟨F,hF,r,hr,ht⟩ := sample _ _ (R.sample_span hu) _ (half_pos he)
  refine ⟨F,hF,r,hr,fun rs hn hz g ↦ ?_⟩
  have z := dist_triangle (coeff R.unitaryAction x y g) (u g) (F rs g)
  simp only [dist_eq_norm] at z
  exact z.trans_lt
    ((add_lt_add (hg g) (ht rs hn hz g)).trans_eq (add_halves ε))

end Representative

end BMSZ.Theory.GoodIntegral

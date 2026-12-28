import CombUnipotent.Theory.GoodIntegralExpansion

/-! # Recovering the whole Hilbert action from successive row integrals -/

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

def recursive : Set ((M.obj R.p).G → ℂ) :=
  {u | ∃ x y f, Expansion M R.p x y f ∧
    u = fun h ↦ (M.obj R.p).det h ^ R.e.val * f h}

theorem recursive_iff (u : (M.obj R.p).G → ℂ) :
    u ∈ R.recursive ↔ ∃ x ∈ R.tests, ∃ y ∈ R.tests, u = coeff R.unitaryAction x y := by
  constructor
  · rintro ⟨x,y,f,h,rfl⟩
    obtain ⟨hx,hy,hf⟩ := h.sound
    refine ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,?_⟩
    funext g
    rw [R.completed,R.matrix,hf]
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    refine ⟨x,y,_,expansion M R.p hx hy,?_⟩
    funext g
    rw [R.completed,R.matrix]

/-- Uniform approximation on the whole group. No control of a stronger
weighted norm on arbitrary vectors of the Hilbert completion is needed. -/
theorem approximate (x y : R.H) {ε : ℝ} (he : 0 < ε) :
    ∃ f ∈ Submodule.span ℂ R.recursive, ∀ g, ‖coeff R.unitaryAction x y g - f g‖ < ε := by
  have hm : Submodule.span ℂ R.recursive = matrices R.unitaryAction R.tests :=
    congrArg (Submodule.span ℂ) (Set.ext R.recursive_iff)
  rw [hm]
  exact GoodIntegral.approximate R.unitaryAction R.dense x y he

theorem positive_coefficient :
    ∃ f ∈ R.recursive, 0 < (f 1).re ∧
      ∃ z ∈ R.tests, z ≠ 0 ∧ f = coeff R.unitaryAction z z := by
  obtain ⟨x,hx,hn⟩ := nonzero M R.p
  let z := R.embed (R.transport.i x)
  have hz : z ∈ R.tests := ⟨x,hx,rfl⟩
  have hu : z ≠ 0 := by
    have h := R.injective.comp R.transport.i.injective
    exact fun he ↦ hn (h (he.trans (by simp)))
  refine ⟨_,(R.recursive_iff _).mpr ⟨z,hz,z,hz,rfl⟩,?_,z,hz,hu,rfl⟩
  rw [Positive.coeff,map_one]
  change 0 < RCLike.re (⟪z,z⟫_ℂ)
  rw [inner_self_eq_norm_sq]
  exact pow_pos (norm_pos_iff.mpr hu) _

end Representative

end BMSZ.Theory.GoodIntegral

import CombUnipotent.Theory.JAMSFormComparison

/-! # Comparison by a polynomial root of the form ratio -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Orbit Module

theorem bilinear_identification {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {W
    : Type} [AddCommGroup W] [Module ℂ W] (f : V ≃ₗ[ℂ] W) {B : LinearMap.BilinForm ℂ W} {Q :
    LinearMap.BilinForm ℂ V} (hB : B.Nondegenerate) (hQ : Q.Nondegenerate) {ε : ℂ} (hb : ∀ x y, B y
    x = ε * B x y) (hq : ∀ x y, Q y x = ε * Q x y) :
    ∃ e : V ≃ₗ[ℂ] W, ∀ x y, B (e x) (e y) = Q x y := by
  let P := B.comp f.toLinearMap f.toLinearMap
  have hP : P.Nondegenerate := hB.congr f.symm
  have hp : ∀ x y, P y x = ε * P x y := fun x y => hb (f x) (f y)
  obtain ⟨A, hr⟩ := form_ratio_exists P Q hP
  have hi := form_ratio_injective hr hQ
  have ha := form_ratio_adjoint hr hp hq
  obtain ⟨g, hg⟩ := form_ratio_sqrt hi ha
  refine ⟨g.trans f, ?_⟩
  intro x y
  exact (hg x y).trans (hr x y)

end BMSZ.Theory.Paper.JAMS.Family

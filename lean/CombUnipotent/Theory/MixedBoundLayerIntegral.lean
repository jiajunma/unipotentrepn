import CombUnipotent.Theory.MixedBoundLayerKernel
import CombUnipotent.Analysis.IntegralTenAdvance

/-! # Identification of the given theta quotient without a primitive-ideal input -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module
open Analysis.StarExact MeasureTheory
open _root_.ILS Orbit.MYD

open RadialPolynomial Analysis.Heisenberg
attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient
  Symplectic.Two.model_poly

variable {S A : Stage} {x : ℕ} {X : Smooth A} (T : Theta S X x)
  {b : Witness X} {Λ : T.Integral b}

variable {D : LocalData} [LocalAssumptions D] (u : OrbitFrame S)
  (P : Central.Parameters D S) (d : S.toClassicalGroup.CoverData)
  (hcy : S.cycles = lines d u.orbit) (ho : OrbitInput S.rows (root S.sig.kind))
  (e : Estimates u P) (hp : Predecessor A)
  (hz : Infinitesimal T.d S.center.incl (S.center.character S.rows))

include u P d hcy ho e hp hz

set_option maxHeartbeats 1200000 in
theorem theta_identifies (M : T.Matching b Λ) : T.Identifies Λ := by
  obtain ⟨hl,_⟩ := T.positive_bound b hp Λ
  obtain ⟨L,hL,hw,hlq,he⟩ := hl.projects
  have heq : ∀ g x, L (T.output g x) = T.quotient b Λ g (L x) := by
    intro g x
    exact (map_smul L (T.after.val g) (full T.Ω T.input g x)).trans
      (congrArg (T.after.val g • ·) (he g x))
  have ht := M.full
  have hr := M.integral
  rw [hcy,M.equal.2.1] at ht
  rw [hcy,M.equal.1] at hr
  have : IsClosed (Λ.matrix.form.ker : Set (CompletedTensor X.E (Model T.l))) :=
    Pairing.closed_kernel Λ.matrix.continuous_form
  obtain ⟨l,ho',he'⟩ :=
    identify T.rep u P d ho.dualOrbit e T.complete T.genuine hz ht.1 hr.1 hw hL.surjective heq
  exact ⟨l,fun z ↦ (ho' _).trans (hlq z),he'⟩

end BMSZ.Theory.MixedBound

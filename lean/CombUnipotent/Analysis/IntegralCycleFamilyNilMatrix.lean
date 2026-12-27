import CombUnipotent.Analysis.IntegralCycleFamilyNilCharacteristic
import CombUnipotent.Analysis.IntegralCycleFamilyParabolicSymbols

/-! # Nilpotence on the support of admissible modules -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace NilSupport

variable {V E K G I : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup E] [Module ℂ E] [Group G] [Group K] [Fintype I] [TopologicalSpace E]
  {P : Paths V G I} {π : G →* (E →L[ℂ] E)} {i : K →* G} {F : Layers V E}
  (f : Layers.Good P i π F) (hl : PolynomialImage.LinearPaths P)

include f hl

/-- Although polynomial variables have redundant labels, equality as
functions on matrices implies equality of operators on this graded module. -/
theorem same_action {p q : Poly V} (h : ∀ x, ev x p = ev x q) (y : F.Gr) :
    p • y = q • y := by
  obtain ⟨A,hA⟩ := PolynomialImage.symbol_linear f hl
  let b := Module.finBasis ℂ (Module.End ℂ V)
  have hq : Weak.expansion b p = Weak.expansion b q := by
    apply MvPolynomial.funext
    intro z
    rw [← MvPolynomial.aeval_eq_eval,Weak.expansion_eval,Weak.expansion_eval,h]
  rw [← Weak.expansion_action b A hA p,hq,Weak.expansion_action b A hA]

variable [TopologicalSpace K] [MeasurableSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [BorelSpace K] {dk : Measure K} [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] [dk.IsInvInvariant]
  {H : Type} [Group H] {Q : ClassicalSpace V} {s : PolarOrbit.Cover H Q} {ρ : K → H}

/-- The support consists of nilpotent matrices. Only the ordinary
admissibility and compact extension of the source filtration are used. -/
theorem matrix (ha : Layers.Admits dk i π) (hm : QuotientDual.Admissible dk i π)
    (hext : Cycle.Extends s ρ f.compact) {x : Module.End ℂ V}
    (hx : Moment.point x ∈ Module.support (Poly V) F.Gr) :
    x ^ finrank ℂ V = 0 := by
  apply nilpotent
  intro p h0 hi
  obtain ⟨v,hv,d,_⟩ := hext
  have hp (k : K) (y : F.Gr) : f.graded k (p • y) = p • f.graded k y := by
    change f.compact k (p • y) = p • f.compact k y
    rw [← congrFun hv k,Function.comp_apply,d.semi]
    apply same_action f hl
    intro z
    rw [Moment.conjugate_eval,hi]
  have := Polarized.graded_noetherian f
  have hr := Ideal.radical_mono (Module.annihilator_le_of_mem_support hx)
    (invariant f ha hm h0 hp)
  rw [(Moment.point x).isPrime.radical] at hr
  exact RingHom.mem_ker.mp hr

end NilSupport

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds

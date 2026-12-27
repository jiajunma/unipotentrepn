import CombUnipotent.Analysis.IntegralCycleFamilyNilDegree

/-! # Compact kernels on the associated graded module -/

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

variable {V E K G I : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  [Group G] [Group K] [Fintype I] [TopologicalSpace E] [TopologicalSpace K] [MeasurableSpace K]
  {P : Paths V G I} {π : G →* (E →L[ℂ] E)} {i : K →* G} {F : Layers V E}
  (f : Layers.Good P i π F) (dk : Measure K)

/-- A finite compact kernel reproduces the graded vector against every
algebraic linear functional. No topology on the graded module is used. -/
def Reproduces (κ : K → ℂ) (x : F.Gr) : Prop :=
  ∀ L : Dual ℂ F.Gr, L x = ∫ k, κ k * L (f.graded k⁻¹ x) ∂dk

variable {f dk} {κ : K → ℂ} {x : F.Gr}

omit [TopologicalSpace K] in
theorem Reproduces.mul (hx : Reproduces f dk κ x) {p : Poly V}
    (hp : ∀ k y, f.graded k (p • y) = p • f.graded k y) :
    Reproduces f dk κ (p • x) := by
  intro L
  simp only [hp]
  exact hx (L.comp (Symbol.algebra F.symbol F.commute p))

variable [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K]
  [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] [dk.IsInvInvariant]

/-- Every homogeneous symbol has such a kernel. Use the finite
representation on the actual filtration step, then project to the symbol. -/
theorem reproduces_term (f : Layers.Good P i π F) (ha : Layers.Admits dk i π)
    (n : ℕ) (x : F.space n) :
    ∃ κ : K → ℂ, Continuous κ ∧ FiniteKernel κ ∧ Reproduces f dk κ (F.term n x) := by
  have := ha.group
  have := ha.poly
  have := ha.separated
  have := f.finite n
  let σ : K →* ((F.space n) →L[ℂ] (F.space n)) := {
    toFun k := LinearMap.toContinuousLinearMap (onTerm f n k)
    map_one' := ContinuousLinearMap.ext fun y ↦ by
      change onTerm f n 1 y = y
      rw [map_one]
      rfl
    map_mul' k j := ContinuousLinearMap.ext fun y ↦ by
      change onTerm f n (k*j) y = onTerm f n k (onTerm f n j y)
      rw [map_mul]
      rfl }
  have hs : Continuous fun k ↦ π (i k) x.val := by
    simpa only [Function.comp_def,map_inv,inv_inv] using (ha.strong x.val).comp continuous_inv
  have ht : Continuous fun k ↦ σ ((MonoidHom.id K) k) x :=
    hs.subtype_mk (fun k ↦ f.stable n k _ x.prop)
  have hf : FiniteOrbit (MonoidHom.id K) σ x := by
    unfold FiniteOrbit
    infer_instance
  obtain ⟨κ,hκ,hfin,he⟩ := StarExact.reproduced_inverse
    (finite_reproduced dk (MonoidHom.id K) σ x ht hf)
  refine ⟨κ,hκ,hfin,fun L ↦ ?_⟩
  have hm (k : K) : f.graded k (F.term n x) = F.term n (onTerm f n k x) :=
    (on_term f n x k).symm
  simp only [hm]
  exact he (L.comp (F.term n)).toContinuousLinearMap

end NilSupport

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds

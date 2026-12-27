import CombUnipotent.Analysis.IntegralCycleFamilyParabolicSupport
import CombUnipotent.Orbit.FullLevi
import CombUnipotent.Orbit.LeviMaximum

/-! # The saturated Levi orbit and the moving flag locus -/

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

namespace Weak
open Isotropic

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {P : Submodule ℂ V} (hp : Isotropic C P)
  (e : W ≃ₗ[ℂ] middle C P) (D : Set (Module.End ℂ W))

/-- The full classical group saturation of the product of the zero
orbit and the middle orbit, translated by the nilradical. The flag is
fixed before taking the saturation. -/
def saturation : Set (Module.End ℂ V) :=
  {T | ∃ Y ∈ D, ∃ S ∈ hp.fullSet 0 (e.conj Y), FullOrbit C S T}

private theorem kills_outer {T : Module.End ℂ V} {Q : Submodule ℂ V}
    {ys : DualPart} {k : ℕ} (h : Levi.Flag C T ys [k] Q) {v : V} (hv : v ∈ Q) : T v = 0 := by
  have hz := h.outer 1
  rw [pow_one,show Orbit.ranks [k] 1 = 0 from rfl,Submodule.finrank_eq_zero] at hz
  have hm : T v ∈ Q.map T := ⟨v,hv,rfl⟩
  rwa [hz,Submodule.mem_bot] at hm

/-- For nilpotent support this fixed flag description is equivalent
to the union over flags with matching middle ranks. In particular the
rank test does not add any geometric hypothesis to the support theorem. -/
theorem saturation_eq (hD : ∀ Y ∈ D, e.conj Y ∈ hp.adapted.space.g ∧ IsNilpotent Y) :
    saturation hp e D = scalar_locus C (finrank ℂ P) D := by
  ext T
  constructor
  · rintro ⟨Y,hY,S,hS,h⟩
    obtain ⟨hg,n,hn⟩ := hD Y hY
    have hc := nilpotent_columns hn
    rw [hp.fullSet_eq (zero_columns rfl) hg (hc.conj e)] at hS
    have ht := h.skew hS.1
    obtain ⟨g,hg',he⟩ := h
    have hf := hS.2.transport hg' he
    exact ⟨ht,_,hf.null,g.finrank_map_eq P,fun _ hv ↦ kills_outer hf hv,Y,hY,
      fun j ↦ (hf.residual j).trans (hc j).symm⟩
  rintro ⟨ht,Q,hq,hd,hv,Y,hY,hr⟩
  obtain ⟨hg,n,hn⟩ := hD Y hY
  have hc := nilpotent_columns hn
  obtain ⟨g,hg',he⟩ := hq.conjugate hp.null hd
  have hi (x) (hx : x ∈ Q) : T x ∈ Q := by rw [hv x hx]; exact Q.zero_mem
  have hz : T.restrict hi = 0 :=
    LinearMap.ext fun x ↦ Subtype.ext (hv _ x.prop)
  have hf : Levi.Flag C T (jordanColumns Y n) [finrank ℂ P] Q :=
    ⟨hq,hi,by rw [hz]; exact zero_columns hd,fun j ↦ (hr j).trans (hc j)⟩
  have hi' (x) : g.conj T (g x) = g (T x) := by
    rw [LinearEquiv.conj_apply_apply,g.symm_apply_apply]
  refine ⟨Y,hY,g.conj T,?_,FullOrbit.symm ⟨g,hg',hi'⟩⟩
  rw [hp.fullSet_eq (zero_columns rfl) hg (hc.conj e)]
  have hs := hf.transport hg' hi'
  rw [he] at hs
  exact ⟨C.conj_mem_g hg' ht,hs⟩

end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds

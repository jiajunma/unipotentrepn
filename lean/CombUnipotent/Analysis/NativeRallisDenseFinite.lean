import CombUnipotent.Analysis.NativeRallisDenseSections
import CombUnipotent.Analysis.IntegralCycleFamilyGlobalization

/-!
# Compact finite vectors of two actions related by a dense embedding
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

open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds
open StarExact.Decay

variable {U : ClassicalGroup} {X Y : Type}
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [PolynormableSpace ℂ Y] [T2Space Y]
  {t : U.G → X →L[ℂ] X} {r : U.G →* (Y →L[ℂ] Y)} {d : X →L[ℂ] Y}
  (hi : Function.Injective d) (he : ∀ g x, d (t g x) = r g (d x))

include hi he in
omit [PolynormableSpace ℂ Y] [T2Space Y] in
theorem monoid_of_injection : ∃ π : U.G →* X →L[ℂ] X, ⇑π = t := by
  have ho : t 1 = 1 := by
    ext x
    apply hi
    rw [he,map_one]
    rfl
  have hm (g h) : t (g*h) = t g * t h := by
    ext x
    apply hi
    change d (t (g*h) x) = d (t g (t h x))
    rw [he,he,he,map_mul]
    rfl
  exact ⟨⟨⟨t,ho⟩,hm⟩,rfl⟩

variable {Z : Type} [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
  {ρ : U.G → Z →L[ℂ] Z} {M : Pairing Y Z}
  (c : BMSZ.Analysis.StarExact.CompactSource U.dk U.native.K.subtype r ρ M)
  (ha : Accepts U.dk (fun k ↦ (U.native.K.subtype k)⁻¹) t {κ | Continuous κ})
  (hd : DenseRange d)

include c ha he hd in
omit [IsTopologicalAddGroup X] [PolynormableSpace ℂ Y] [T2Space Y] in
theorem contains_finite (y : Y) (hy : FiniteOrbit U.native.K.subtype r y) :
    y ∈ Set.range d := by
  have hcont : Continuous fun k ↦ r (U.native.K.subtype k) y := by
    simpa only [Function.comp_def,map_inv,inv_inv] using (c.inverse y).comp continuous_inv
  exact reproduced_mem_range c.paired c.finite ha c.weak he (hd y)
    (reproduced_inverse (finite_reproduced U.dk U.native.K.subtype r y hcont hy))

include c ha hi he hd in
theorem compact_equivalence :
    ∃ π : U.G →* X →L[ℂ] X, ⇑π = t ∧
      ∃ e : finiteSpace U.native.K.subtype π ≃ₗ[ℂ] finiteSpace U.native.K.subtype r,
        ∀ x, (e x).val = d x.val := by
  obtain ⟨π,rfl⟩ := monoid_of_injection (U := U) hi he
  obtain ⟨e,hu⟩ := Globalization.finite_equiv (t := π) hi he
    (contains_finite he c ha hd)
  refine ⟨π,rfl,e,fun x ↦ ?_⟩
  simpa only [e.symm_apply_apply] using (hu (e x)).symm

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

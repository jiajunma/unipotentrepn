import CombUnipotent.Theory.GoodIntegralFullSupport
import CombUnipotent.Analysis.IntegralCompareAdditive

/-! # Passing the support bound through a map onto compact finite vectors -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Residual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

open SquareRoot FullBound

open ClassicalGroup

section
variable {K D X Y : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K] [Group D]
  [IsTopologicalGroup K] [BorelSpace K] [CompactSpace K] {dk : Measure K} [IsFiniteMeasure dk]
  [dk.IsMulRightInvariant]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {i : K →* D} {t : D →* (X →L[ℂ] X)} {r : D →* (Y →L[ℂ] Y)}
  [SeparatingDual ℂ X] [SeparatingDual ℂ Y]
  [dk.IsOpenPosMeasure] [dk.IsInvInvariant]

/-- A preimage of this vector suffices for the compact averaging argument. -/
theorem lift_vector
    (hs : ∀ x, Continuous fun k ↦ t (i k)⁻¹ x)
    (ha : Accepts dk (fun k ↦ (i k)⁻¹) t {κ | Continuous κ})
    {q : X →L[ℂ] Y} (he : ∀ g x, q (t g x) = r g (q x))
    {y : Y} (hy : FiniteOrbit i r y) (h : y ∈ Set.range q) :
    ∃ x, FiniteOrbit i t x ∧ q x = y := by
  obtain ⟨x,rfl⟩ := h
  have hc : Continuous fun k ↦ r (i k) (q x) := by
    simp only [← he]
    simpa only [Function.comp_def,map_inv,inv_inv] using
      q.continuous.comp ((hs x).comp continuous_inv)
  obtain ⟨κ,hκ,hf,h⟩ := StarExact.reproduced_inverse (finite_reproduced dk i r (q x) hc hy)
  obtain ⟨v,hv,hv'⟩ := orbit_of_average hs ha hκ hf x
  refine ⟨v,hv,(SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun L ↦ ?_⟩
  exact (hv' (L.comp q)).trans (by
    simp only [ContinuousLinearMap.comp_apply,he]
    exact (h L).symm)
end

variable {U : ClassicalGroup} {a : U.CoverData} {ys : DualPart}
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [SeparatingDual ℂ X] [SeparatingDual ℂ Y]
  {t : U.G → X →L[ℂ] X} {r : U.G → Y →L[ℂ] Y}

/-- The target already has a good filtration, so no analytic extension
of a differential from a dense subspace is needed. -/
theorem through_finite (hX : Controlled a ys t)
    (hs : ∀ x, Continuous fun k ↦ t (U.native.K.subtype k)⁻¹ x)
    (ha : Accepts U.dk (fun k ↦ (U.native.K.subtype k)⁻¹) t {κ | Continuous κ})
    (q : X →L[ℂ] Y) (he : ∀ g x, q (t g x) = r g (q x))
    (hq : ∀ y, FiniteOrbit U.native.K.subtype r y → y ∈ Set.range q)
    {G : Layers U.V Y}
    (g : Layers.Good (U.native.paths a.finite) U.native.K.subtype r G) :
    ∀ T ∈ Weak.matrices (A := U) G, Below T ys := by
  obtain ⟨F,h,hF⟩ := hX
  obtain ⟨A,hA⟩ := h.differential
  obtain ⟨B,_⟩ := g.differential
  have hb (a x) : q.toLinearMap (F.act a x) = B.act a (q.toLinearMap x) := by
    rw [← hA]
    exact A.intertwines_act q he B a x
  have := h.good
  have hg : Layers.Good (U.native.paths a.finite) U.native.K.subtype r
      (F.image q.toLinearMap B.act hb) := by
    refine ⟨g.one,g.mul,⟨B,rfl⟩,?_,?_,?_,F.image_finite _ _ hb⟩
    · rintro n k _ ⟨x,hx,rfl⟩
      exact ⟨_,h.stable n k x hx,he _ _⟩
    · intro n
      have := h.finite n
      change FiniteDimensional ℂ ((F.space n).map q.toLinearMap)
      infer_instance
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := lift_vector (t := h.hom) (r := g.hom) hs ha he hy (hq y hy)
      obtain ⟨n,hn⟩ := h.exhaustive x hx
      exact ⟨n,x,hn,rfl⟩
  exact fun T hT ↦ hF T (Module.support_subset_of_surjective _ (F.onto_image _ _ hb)
    (Weak.support_le g hg hT))

end BMSZ.Theory.GoodIntegral.Residual

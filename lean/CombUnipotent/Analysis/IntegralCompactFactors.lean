import CombUnipotent.Analysis.IntegralCompactFixed

/-! # A single valid filtration forces the vacuum twist to factor through the matrix image -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.PolynomialImage
open Module
open scoped Classical

open MeasureTheory MvPolynomial QuotientDual
open scoped ComplexConjugate

open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit OrbitFibre
variable {V G K : Type*} [AddCommGroup V] [Module ℂ V] [Group G] [Group K]
  {Q : ClassicalSpace V} {s : PolarOrbit.Cover G Q} {ρ : K →* G}
variable {U H I : Type*} [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [Group H] [Fintype I] {t : H →* (U →L[ℂ] U)} {P : Paths V H I} {i : K →* H}
  {F : Layers V U}
  (hF : Layers.Good P i t F)
variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] {dk : Measure K} [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]
  [dk.IsMulRightInvariant] (c : RealMatrix s ρ) (ht : Layers.Admits dk i t)

omit [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] [dk.IsMulRightInvariant] [BorelSpace K] in
include c ht in
theorem factors_of_extension (hd : Cycle.Extends s ρ hF.compact) : Factors s ρ i t := by
  obtain ⟨v,hv,d,hd⟩ := hd
  let χ := s.vacuum.comp ρ
  let A := scaled χ (ambient t i)
  have := ht.group
  have := ht.poly
  have := ht.dual
  have ha (x : U) : Continuous fun k ↦ A k x := by
    have hs : Continuous fun k ↦ t (i k) x := by
      simpa only [Function.comp_def,map_inv,inv_inv] using (ht.strong x).comp continuous_inv
    exact c.vacuum.smul hs
  intro k l h x hx
  have hz (z : F.Gr) : scaled χ (onAll hF) (k⁻¹*l) z = z := by
    have hm : s.rep (ρ (k⁻¹*l)) = s.rep 1 := by
      rw [map_mul,map_inv,map_mul,map_inv,h,inv_mul_cancel,map_one]
    have he := MatrixMap.lift_eq (s := s) (f := fun g ↦ d.twist g z) (hd z) hm
    rw [map_one,one_apply_eq_self] at he
    rw [OrbitFibre.Polarized.Compatible.twist_apply,
      show v (ρ (k⁻¹*l)) = hF.compact (k⁻¹*l) from congrFun hv _] at he
    exact he
  have he := congrArg (A k) (fixed_on_finite hF χ ha hz hx)
  change A k (A (k⁻¹*l) x) = A k x at he
  rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel_left] at he
  exact he.symm

end BMSZ.Analysis.SectionTen.Moment.PolynomialImage

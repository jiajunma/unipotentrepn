import CombUnipotent.Analysis.IntegralCompactDescent

/-! # Triviality on the associated graded implies triviality on compact finite vectors -/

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

def ambient (t : H →* (U →L[ℂ] U)) (i : K →* H) : K →* Module.End ℂ U where
  toFun k := (t (i k)).toLinearMap
  map_one' := by rw [map_one,map_one]; rfl
  map_mul' k l := by rw [map_mul,map_mul]; rfl

omit [TopologicalSpace U] in
theorem term_lower {n : ℕ} {x : F.space (n+1)} (he : F.term (n+1) x = 0) :
    x.val ∈ F.space n := by
  have h : F.pureSection (n+1) x ∈ F.lower := (Submodule.Quotient.mk_eq_zero _).mp he
  have e := h n
  change (if n+1 = n+1 then x.val else 0) ∈ F.space n at e
  simpa using e

variable [TopologicalSpace K] [CompactSpace K] [SeparatingDual ℂ U]
theorem fixed_on_finite (χ : K →* ℂ)
    (hc : ∀ x, Continuous fun l ↦ scaled χ (ambient t i) l x)
    {k : K} (h : ∀ z : F.Gr, scaled χ (onAll hF) k z = z)
    {x : U} (hx : FiniteOrbit i t x) :
    scaled χ (ambient t i) k x = x := by
  obtain ⟨n,hn⟩ := (hF.exhausts _).mp hx
  clear hx
  induction n generalizing x with
  | zero =>
    rw [F.start,Submodule.mem_bot] at hn
    rw [hn,map_zero]
  | succ n ih =>
    apply fixed_difference _ hc
    apply ih
    let y : F.space (n+1) := ⟨x,hn⟩
    have hz : F.term (n+1) (scaled χ (onTerm hF (n+1)) k y - y) = 0 := by
      rw [map_sub,scaled_term,h,sub_self]
    exact term_lower hz

end BMSZ.Analysis.SectionTen.Moment.PolynomialImage

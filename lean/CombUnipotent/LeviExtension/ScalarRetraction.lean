import CombUnipotent.Analysis.IntegralGoodRank

/-! # A reverse map outside the support of the quotient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.StarExact Analysis.QuotientDual
open Module Orbit Orbit.SYD Moment
open scoped Classical

variable {V E F : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup E] [Module (Poly V) E] [AddCommGroup F] [Module (Poly V) F]

/-- Off the support of a finite quotient, the inclusion admits a
reverse map whose composites are multiplication by one polynomial
equal to one at the given point. -/
theorem scalar_retraction {Q : Type*} [AddCommGroup Q] [Module (Poly V) Q]
    [Module.Finite (Poly V) Q] (f : E →ₗ[Poly V] F) (q : F →ₗ[Poly V] Q)
    (hf : Function.Injective f) (hex : f.range = q.ker)
    {x : Module.End ℂ V} (ho : Moment.point x ∉ Module.support (Poly V) Q) :
    ∃ (c : Poly V) (g : F →ₗ[Poly V] E), ev x c = 1 ∧
      (∀ z, g (f z) = c • z) ∧ ∀ z, f (g z) = c • z := by
  rw [Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus] at ho
  obtain ⟨p,hp,hx⟩ := Set.not_subset.mp ho
  have hn : ev x p ≠ 0 := fun h ↦ hx (RingHom.mem_ker.mpr h)
  let c := MvPolynomial.C (ev x p)⁻¹ * p
  have hc : c ∈ Module.annihilator (Poly V) Q := Ideal.mul_mem_left _ _ hp
  have h (y : F) : c • y ∈ f.range := by
    rw [hex, LinearMap.mem_ker, map_smul]
    exact Module.mem_annihilator.mp hc _
  let d : F →ₗ[Poly V] f.range :=
    (c • (LinearMap.id : F →ₗ[Poly V] F)).codRestrict f.range h
  let e := LinearEquiv.ofInjective f hf
  let g := e.symm.toLinearMap.comp d
  have hg (y : F) : f (g y) = c • y :=
    congrArg Subtype.val (e.apply_symm_apply (d y))
  refine ⟨c,g,?_,fun z ↦ hf ?_,hg⟩
  · simp [c, ev, show MvPolynomial.eval (fun a : Coordinate V ↦ a x) p ≠ 0 from hn]
  rw [hg,map_smul]

end BMSZ.Theory.LeviExtension

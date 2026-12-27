import CombUnipotent.Analysis.IntegralCompactSemi

/-! # Recovering the cover character after polynomial continuation -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.PolynomialImage
open Module
open scoped Classical

open MeasureTheory MvPolynomial QuotientDual
open scoped ComplexConjugate

open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit OrbitFibre
variable {V G K : Type*} [AddCommGroup V] [Module ℂ V] [Group G] [Group K]
  {Q : ClassicalSpace V} {s : PolarOrbit.Cover G Q} {ρ : K →* G}
variable {E T : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup T] [Module ℂ T]
variable [FiniteDimensional ℂ V] (hc : Cycle.Covers s ρ)

open OrbitFibre.Polarized
variable [Module (Poly V) E] [IsScalarTower ℂ (Poly V) E]

def scaled {L : Type*} [Group L] (χ : L →* ℂ) (d : L →* Module.End ℂ E) :
    L →* Module.End ℂ E where
  toFun l := χ l • d l
  map_one' := by rw [map_one,map_one,one_smul]
  map_mul' g l := by
    ext x
    simp only [map_mul,mul_apply_eq_comp,LinearMap.smul_apply,map_smul,mul_smul]
    exact smul_comm _ _ _

theorem scaled_apply {L : Type*} [Group L] (χ : L →* ℂ) (d : L →* Module.End ℂ E)
    (l : L) (x) : scaled χ d l x = χ l • d l x := rfl

include hc in
theorem extend_graded (A : Coordinate V →ₗ[ℂ] Module.End ℂ E)
    (hA : ∀ a (x : E), X (R := ℂ) a • x = A a x)
    (d : K →* Module.End ℂ E)
    (he : ∀ k (p : Poly V) (x : E), d k (p • x) =
      rename (Moment.conjugate (s.rep (ρ k)⁻¹)) p • d k x)
    (hp : ∀ x, Extends s ρ (fun k ↦ s.vacuum (ρ k) • d k x)) :
    Cycle.Extends s ρ (fun k ↦ (d k).toAddMonoidHom) := by
  obtain ⟨r,hr,hk⟩ := action hc (scaled (s.vacuum.comp ρ) d) hp
  have hs : ∀ g (p : Poly V) (x : E), r g (p • x) =
      rename (Moment.conjugate (s.rep g⁻¹)) p • r g x := by
    apply extend_semi hc A hA hr
    intro k p x
    rw [hk,scaled_apply,scaled_apply,he,smul_comm]
  let u (g : G) : E →+ E := s.vacuum g⁻¹ • (r g).toAddMonoidHom
  have hu (g) (x : E) : u g x = s.vacuum g⁻¹ • r g x := rfl
  have hm : Compatible s u := by
    constructor
    · intro x
      rw [hu,inv_one,map_one,map_one,one_smul]
      rfl
    · intro g l x
      rw [hu,hu,hu,mul_inv_rev,map_mul,map_mul,mul_apply_eq_comp,map_smul,
        mul_comm,mul_smul]
    · intro g a x
      rw [hu,hu,map_smul,smul_comm]
    · intro g p x
      rw [hu,hu,hs,smul_comm]
  refine ⟨u,funext (fun k ↦ AddMonoidHom.ext fun x ↦ ?_),hm,fun x ↦ ?_⟩
  · change u (ρ k) x = d k x
    rw [hu,hk,scaled_apply,MonoidHom.comp_apply,← mul_smul,← map_mul,inv_mul_cancel,
      map_one,one_smul]
  · have e (g : G) : hm.twist g x = r g x := by
      rw [Compatible.twist_apply,hu,← mul_smul,← map_mul,mul_inv_cancel,map_one,one_smul]
    simp only [e]
    exact hr x

end BMSZ.Analysis.SectionTen.Moment.PolynomialImage

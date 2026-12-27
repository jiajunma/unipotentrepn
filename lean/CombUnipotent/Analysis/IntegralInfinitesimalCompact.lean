import CombUnipotent.Analysis.IntegralInfinitesimalRank

/-! # The actual compact Lie algebra suffices for tangency on the polarized slice -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Infinitesimal
open Module LinearMap BMSZ.Orbit MvPolynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {T B : Module.End ℂ V}
  {xs : DualPart}

open ClassicalSpace.MomentTangent
variable {D : ClassicalSpace V} {q : Module.End ℂ V}

theorem skew_commutator [FiniteDimensional ℂ V] (ht : T ∈ D.g) (hb : B ∈ D.g)
    (eq : B = q*T - T*q) : ∃ w ∈ D.g, B = w*T - T*w := by
  have ha : D.bilAdjoint D q * T - T * D.bilAdjoint D q = -B := by
    ext y
    apply D.form_ext_right
    intro x
    have hx := hb x y
    rw [eq,LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,map_sub,LinearMap.sub_apply]
      at hx
    have hh := ht x (D.bilAdjoint D q y)
    rw [D.bilAdjoint_spec] at hh
    rw [LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,LinearMap.neg_apply,map_neg,
      map_sub,D.bilAdjoint_spec,eq,LinearMap.sub_apply]
    linear_combination (ht (q x) y) - hh + hx
  refine ⟨_,D.g.smul_mem ((2:ℂ)⁻¹) (skew_part D q),?_⟩
  rw [smul_mul_assoc,mul_smul_comm,← smul_sub,sub_mul,mul_sub,sub_sub_sub_comm,← eq,ha,
    sub_neg_eq_add,← two_smul ℂ,inv_smul_smul₀ two_ne_zero]

theorem compact_commutator (ht : T ∈ D.p) (hb : B ∈ D.p)
    (hq : q ∈ D.g) (eq : B = q*T - T*q) : ∃ w ∈ D.k, B = w*T - T*w := by
  have hm (r s : Module.End ℂ V) : D.theta (r*s) = D.theta r * D.theta s := by
    ext
    rw [mul_apply_eq_comp,D.theta_apply,D.theta_apply,D.theta_apply,D.S_sq,mul_apply_eq_comp]
  have ha := congrArg D.theta eq
  rw [map_sub,hm,hm,(D.mem_p.mp ht).2,(D.mem_p.mp hb).2,mul_neg,neg_mul,← neg_sub',neg_inj]
    at ha
  refine ⟨_,D.compactPart_mem hq,?_⟩
  rw [ClassicalSpace.compactPart,smul_mul_assoc,mul_smul_comm,← smul_sub,add_mul,mul_add,add_sub_add_comm,
    ← eq,← ha,← two_smul ℂ,inv_smul_smul₀ two_ne_zero]

theorem source_tangent [FiniteDimensional ℂ V] {F : Poly V → ℂ}
    (h : Jet (point T) (point B) F) (ht : HasColumns T xs)
    (hp : T ∈ D.p) (hb : B ∈ D.p)
    (Z : Set (Module.End ℂ V)) (hz : ∀ p ∈ rankIdeal Z xs, F p = 0) :
    ∃ q ∈ D.k, B = q*T - T*q := by
  obtain ⟨_,he⟩ := (tangent h ht Z hz).commutator ht.nilpotent
  obtain ⟨_,hq,hq'⟩ := skew_commutator hp.1 hb.1 he
  exact compact_commutator hp hb hq hq'

end BMSZ.Analysis.SectionTen.Moment.Infinitesimal

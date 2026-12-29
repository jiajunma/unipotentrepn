import CombUnipotent.AC.Orbit
import CombUnipotent.Analysis.IntegralTangentPolar

/-! # The unique missing block of the source moment differential -/

noncomputable section
namespace BMSZ.AC
open Module LinearMap Orbit Orbit.Levi ClassicalSpace ClassicalSpace.MomentTangent
open Analysis.SectionTen.Moment

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {f b : W →ₗ[ℂ] V}
  {A : Module.End ℂ V} {xs : DualPart}

namespace SourceMoment

/-- This condition makes sense even for a degenerate kernel. -/
def VanishingBlock (P : ClassicalSpace W) (Q : ClassicalSpace V)
    (f : W →ₗ[ℂ] V) (A : Module.End ℂ V) : Prop :=
  ∀ z ∈ ker (P.bilAdjoint Q f), ∀ y ∈ ker (P.bilAdjoint Q f), Q.B z (A y) = 0

theorem pairing (hd : P.IsHoweDual Q) (f b : W →ₗ[ℂ] V) (z y : V) :
    Q.B z (derivative P Q f b y) =
      Q.B z (b (P.bilAdjoint Q f y)) - Q.B (b (P.bilAdjoint Q f z)) y := by
  change Q.B z (b (P.bilAdjoint Q f y) + f (P.bilAdjoint Q b y)) = _
  rw [map_add,← neg_neg (Q.B z (f _)),← P.bilAdjoint_spec_left Q hd f,
    P.bilAdjoint_spec,sub_eq_add_neg]

theorem missing (hd : P.IsHoweDual Q) (f b : W →ₗ[ℂ] V) :
    VanishingBlock P Q f (derivative P Q f b) := by
  intro z hz y hy
  rw [pairing hd,mem_ker.mp hz,mem_ker.mp hy,map_zero,map_zero,map_zero,
    LinearMap.zero_apply,sub_zero]

/-- Split the adjoint by an inner inverse. The resulting idempotent
need not be self-adjoint. -/
theorem lift (hd : P.IsHoweDual Q) (ha : A ∈ Q.g) (h : VanishingBlock P Q f A) :
    ∃ b, derivative P Q f b = A := by
  let g := P.bilAdjoint Q f
  obtain ⟨q,hq⟩ := inner_inverse g
  let r := q.comp g
  let b := A.comp q - (2 : ℂ)⁻¹ • (Q.bilAdjoint Q r).comp (A.comp q)
  have hb (y : V) : b (g y) = A (r y) - (2 : ℂ)⁻¹ • Q.bilAdjoint Q r (A (r y)) := rfl
  have hr (z : V) : z - r z ∈ ker g :=
    mem_ker.mpr (by rw [map_sub,show g (r z) = _ from hq z,sub_self])
  have hl (z y : V) : Q.B (Q.bilAdjoint Q r z) y = Q.B z (r y) := by
    rw [Q.B_swap y,Q.bilAdjoint_spec,← Q.B_swap]
  refine ⟨b,?_⟩
  ext y
  apply Q.form_ext_right
  intro z
  have hz := h _ (hr z) _ (hr y)
  simp only [map_sub,LinearMap.sub_apply] at hz
  rw [pairing hd]
  change Q.B z (b (g y)) - Q.B (b (g z)) y = _
  rw [hb,hb,map_sub,map_smul,Q.bilAdjoint_spec,map_sub,LinearMap.sub_apply,
    LinearMap.map_smul,LinearMap.smul_apply,hl,smul_eq_mul,smul_eq_mul]
  linear_combination -hz - ha (r z) y + (1/2 : ℂ) * ha (r z) (r y)

theorem image_iff (hd : P.IsHoweDual Q) (ha : A ∈ Q.g) :
    (∃ b, derivative P Q f b = A) ↔ VanishingBlock P Q f A := by
  constructor
  · rintro ⟨b,rfl⟩
    exact missing hd f b
  exact lift hd ha

end SourceMoment

end BMSZ.AC

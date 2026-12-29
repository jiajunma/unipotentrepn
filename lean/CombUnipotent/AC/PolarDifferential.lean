import CombUnipotent.AC.DifferentialImage

/-! # Surjectivity on the corrected fixed spaces -/

noncomputable section
namespace BMSZ.AC
open Module LinearMap Orbit Orbit.Levi ClassicalSpace ClassicalSpace.MomentTangent
open Analysis.SectionTen.Moment

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {f b : W →ₗ[ℂ] V}
  {A : Module.End ℂ V} {xs : DualPart}

namespace SourceMoment

/-- The corrected involution, expressed with the normalized gradings. -/
def flip (P : ClassicalSpace W) (Q : ClassicalSpace V) (b : W →ₗ[ℂ] V) : W →ₗ[ℂ] V :=
  -(Q.S.comp (b.comp P.S))

theorem at_flip (hd : P.IsHoweDual Q) (hf : f ∈ P.polarization Q)
    (ha : A ∈ Q.p) (h : derivative P Q f b = A) :
    derivative P Q f (flip P Q b) = A := by
  have hg := (P.mem_polarization_iff_adjoint Q hd f).mp hf
  have hs (z w : V) : Q.B z (Q.S w) = Q.d * Q.B (Q.S z) w := by
    rw [Q.S_move,← mul_assoc,Q.d_sq,one_mul]
  ext y
  apply Q.form_ext_right
  intro z
  have he := pairing hd f b (Q.S z) (Q.S y)
  rw [h,show A (Q.S y) = -Q.S (A y) from by rw [ha.2,neg_neg],
    map_neg,Q.B_S] at he
  rw [pairing hd]
  simp only [flip,LinearMap.neg_apply,LinearMap.comp_apply,hg,map_neg]
  rw [hs,Q.S_move (b _)]
  linear_combination Q.d * he + Q.B z (A y) * Q.d_sq

theorem average (hd : P.IsHoweDual Q) (hf : f ∈ P.polarization Q)
    (ha : A ∈ Q.p) (h : derivative P Q f b = A) :
    ∃ c ∈ P.polarization Q, derivative P Q f c = A := by
  let c := (2 : ℂ)⁻¹ • (b + flip P Q b)
  refine ⟨c,?_,?_⟩
  · rw [P.mem_polarization_iff Q hd]
    intro x
    simp only [c,flip,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.neg_apply,
      LinearMap.comp_apply,map_smul,map_add,map_neg,Q.S_sq,P.S_sq]
    rw [← smul_neg,neg_add,neg_neg,add_comm]
  have h' := at_flip hd hf ha h
  ext y
  have hu : derivative P Q f c y =
      (2 : ℂ)⁻¹ • (derivative P Q f b y + derivative P Q f (flip P Q b) y) := by
    simp only [c,derivative,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
      LinearMap.map_smul,map_add,smul_add]
    abel
  rw [hu,h,h',← two_smul ℂ,inv_smul_smul₀ two_ne_zero]

theorem polar_image_iff (hd : P.IsHoweDual Q) (hf : f ∈ P.polarization Q)
    (ha : A ∈ Q.p) :
    (∃ b ∈ P.polarization Q, derivative P Q f b = A) ↔ VanishingBlock P Q f A := by
  constructor
  · rintro ⟨b,_,rfl⟩
    exact missing hd f b
  intro h
  obtain ⟨b,hb⟩ := lift hd ha.1 h
  exact average hd hf ha hb

end SourceMoment

end BMSZ.AC

import CombUnipotent.Analysis.IntegralTangentExact

/-! # The polarized tangent sequence of Lemma 8.21 -/

noncomputable section
namespace BMSZ.ClassicalSpace.MomentTangent
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f b : V →ₗ[ℂ] W}

open BMSZ.Analysis.SectionTen.Moment
variable {xs : DualPart} {p : Module.End ℂ V} {q e : Module.End ℂ W}

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem compact_commute (he : e ∈ D.p) (hq : Commute q e) : Commute (D.compactPart q) e := by
  have hc (x : W) : q (e x) = e (q x) := DFunLike.congr_fun hq.eq x
  show _ * _ = _ * _
  ext x
  rw [mul_apply_eq_comp,mul_apply_eq_comp,compactPart,LinearMap.smul_apply,
    LinearMap.smul_apply,LinearMap.add_apply,LinearMap.add_apply,
    theta_apply,theta_apply,he.2,map_neg,map_neg,hc,hc,he.2,neg_neg,map_smul,map_add]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem compact_variation (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hb : b ∈ C.polarization D) (he : b = variation f p q) :
    b = variation f (C.compactPart p) (D.compactPart q) := by
  have h (x : V) : D.S (f x) = -f (C.S x) := (C.mem_polarization_iff D hd f).mp hf x
  have hh (x : V) : b x = q (f x) - f (p x) := DFunLike.congr_fun he x
  ext x
  have hs := (C.mem_polarization_iff D hd b).mp hb (C.S x)
  rw [C.S_sq,hh,map_sub,h] at hs
  change b x = D.compactPart q (f x) - f (C.compactPart p x)
  rw [compactPart,compactPart,LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.add_apply,theta_apply,theta_apply,h,map_neg,map_neg,map_smul,map_add,← smul_sub]
  have hu : (q (f x) + -D.S (q (f (C.S x)))) - (f (p x) + f (C.S (p (C.S x)))) =
      b x - (D.S (q (f (C.S x))) - -f (C.S (p (C.S x)))) := by rw [hh x]; abel
  rw [hu,hs,sub_neg_eq_add,← two_smul ℂ,inv_smul_smul₀ two_ne_zero]

theorem lemma_8_21 (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hb : b ∈ C.polarization D) (hx : HasColumns (C.momentLeft D f) xs)
    (hy : Below (C.momentRight D f) (DualPart.momentDescent xs (finrank ℂ W)))
    (h : DualPart.RegularDescent xs (finrank ℂ W)) :
    derivative C D f b = 0 ↔ OrbitDirections C.k D.k f (C.momentRight D f) b := by
  rw [full_exact hd hx hy h]
  constructor
  · rintro ⟨p,hp,q,hq,hc,he⟩
    exact ⟨_,C.compactPart_mem hp,_,D.compactPart_mem hq,
      compact_commute (C.momentRight_mem_p D hd f hf) hc,compact_variation hd hf hb he⟩
  rintro ⟨p,hp,q,hq,hc,he⟩
  exact ⟨p,hp.1,q,hq.1,hc,he⟩

omit [FiniteDimensional ℂ W] in
theorem quadratic (C : ClassicalSpace V) (D : ClassicalSpace W) (f b : V →ₗ[ℂ] W)
    (t : ℂ) : C.momentRight D (f + t • b) =
      C.momentRight D f + t • derivative C D f b + t^2 • C.momentRight D b := by
  ext y
  simp only [momentRight,derivative,LinearMap.comp_apply,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,smul_add,smul_smul,pow_two]
  abel

omit [FiniteDimensional ℂ W] in
theorem derivative_mem (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hb : b ∈ C.polarization D) : derivative C D f b ∈ D.p := by
  have hz := C.momentRight_mem_p D hd _ (Submodule.add_mem _ hf (Submodule.smul_mem _ (1:ℂ) hb))
  rw [quadratic,one_smul,one_pow,one_smul] at hz
  have hh := D.p.sub_mem (D.p.sub_mem hz (C.momentRight_mem_p D hd b hb))
    (C.momentRight_mem_p D hd f hf)
  simpa using hh

end BMSZ.ClassicalSpace.MomentTangent

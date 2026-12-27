import CombUnipotent.Analysis.CartanLieWeights

/-! # Infinitesimal split axes in the defining weight basis -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie
open ClassicalSpace RootDensity
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V}

variable {R : Signature} {H : Seed C R} {χ : Coord R.rank → ℝ}
  {A : Module.End ℂ V}

open Real

def gen (H : Seed C R) : Coord R.rank →ₗ[ℝ] Module.End ℂ V where
  toFun t := H.D.b.constr ℂ (fun i ↦ (exponent H t i : ℂ) • H.D.b i)
  map_add' t u := by
    apply H.D.b.ext
    intro i
    simp only [Module.Basis.constr_basis,LinearMap.add_apply,exponent,axis_add,Complex.ofReal_add,add_smul]
  map_smul' c u := by
    apply H.D.b.ext
    intro i
    have he : exponent H (c • u) i = c * exponent H u i := by
      unfold exponent
      rcases H.spectrum.enum i with ⟨j,k,(_|_)⟩|k <;> simp [Weights.axis,Weights.pm]
    simp only [Module.Basis.constr_basis,LinearMap.smul_apply,RingHom.id_apply,he,
      Complex.ofReal_mul,mul_smul]
    exact IsScalarTower.algebraMap_smul ℂ c _

theorem gen_basis (H : Seed C R) (t : Coord R.rank) (i) :
    gen H t (H.D.b i) = (exponent H t i : ℂ) • H.D.b i := by simp [gen]

theorem gen_eigen (H : Seed C R) (u : Coord R.rank) {x : V} {r : ℝ}
    (hx : H.scale u x = (exp r : ℂ) • x) :
    gen H u x = (r : ℂ) • x := by
  refine transport_eigen H.D.b (H.scale u) (gen H u) (fun i ↦ (H.weight u i : ℂ))
    (fun i ↦ (exponent H u i : ℂ)) (H.scale_basis u) (gen_basis H u) ?_ hx
  intro i hi
  exact congrArg Complex.ofReal (exp_injective (Complex.ofReal_injective hi))

theorem gen_real (H : Seed C R) (u : Coord R.rank) : gen H u ∈ real C := by
  constructor
  · suffices C.B.compl₁₂ (gen H u) LinearMap.id + C.B.compl₁₂ LinearMap.id (gen H u) = 0 from
      fun x y ↦ DFunLike.congr_fun (DFunLike.congr_fun this x) y
    apply H.D.b.ext
    intro i
    apply H.D.b.ext
    intro j
    change C.B (gen H u (H.D.b i)) (H.D.b j) + C.B (H.D.b i) (gen H u (H.D.b j)) = 0
    rw [gen_basis,gen_basis]
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,← add_mul,← Complex.ofReal_add]
    by_cases h : C.B (H.D.b i) (H.D.b j) = 0
    · rw [h,mul_zero]
    have he := H.scale_isometry u (H.D.b i) (H.D.b j)
    rw [H.scale_basis,H.scale_basis] at he
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,← mul_assoc] at he
    have h' := mul_right_cancel₀ h (he.trans (one_mul _).symm)
    rw [Seed.weight,Seed.weight,← Complex.ofReal_mul,← Real.exp_add,
      ← Complex.ofReal_one,← Real.exp_zero] at h'
    have heq : exponent H u j + exponent H u i = 0 :=
      Real.exp_injective (Complex.ofReal_injective h')
    rw [add_comm,heq,Complex.ofReal_zero,zero_mul]
  · suffices C.J.comp (gen H u) = (gen H u).comp C.J from DFunLike.congr_fun this
    apply H.D.b.ext
    intro i
    rw [LinearMap.comp_apply,LinearMap.comp_apply,gen_basis,map_smulₛₗ,Complex.conj_ofReal]
    symm
    apply gen_eigen
    rw [← H.scale_real,H.scale_basis,map_smulₛₗ,Complex.conj_ofReal]
    rfl

theorem gen_theta (H : Seed C R) (u : Coord R.rank) :
    C.theta (gen H u) = -gen H u := by
  have h : C.L.comp (gen H u) = -(gen H u).comp C.L := by
    apply H.D.b.ext
    intro i
    rw [LinearMap.comp_apply,LinearMap.neg_apply,LinearMap.comp_apply,gen_basis,map_smul]
    have he : H.scale u (C.L (H.D.b i)) = (exp (-exponent H u i) : ℂ) • C.L (H.D.b i) := by
      rw [scale_L,H.scale_basis,map_smul,Seed.weight,axis_neg]
      rfl
    rw [gen_eigen H u he,Complex.ofReal_neg,neg_smul,neg_neg]
  ext x
  obtain ⟨y,rfl⟩ : ∃ y, C.L y = x :=
    ⟨C.d • C.L x,by rw [map_smul,C.L_sq,smul_smul,C.d_sq,one_smul]⟩
  rw [C.theta_L]
  exact DFunLike.congr_fun h y

theorem gen_inj (H : Seed C R) : Function.Injective (gen H) := by
  intro u v he
  funext i
  let j : Fin R.copies := ⟨0,by cases e : R.kind <;> simp [Signature.copies,e]⟩
  let k := H.spectrum.enum.symm (.inl (i,j,true))
  have h := DFunLike.congr_fun he (H.D.b k)
  rw [gen_basis,gen_basis] at h
  have h' := Complex.ofReal_injective ((smul_left_injective ℂ (H.D.b.ne_zero k)) h)
  unfold exponent k at h'
  rw [H.spectrum.enum.apply_symm_apply] at h'
  exact h'

theorem gen_acts (H : Seed C R) (u : Coord R.rank) : Acts H 0 (gen H u) := by
  intro t
  rw [Pi.zero_apply,Real.exp_zero,Complex.ofReal_one,one_smul]
  apply H.D.b.ext
  intro i
  rw [mul_apply_eq_comp,mul_apply_eq_comp,gen_basis,H.scale_basis,map_smul,map_smul,
    gen_basis,H.scale_basis,smul_comm]

end BMSZ.Analysis.Polar.Lie

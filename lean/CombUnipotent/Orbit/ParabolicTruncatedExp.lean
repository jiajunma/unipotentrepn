import CombUnipotent.Orbit.ParabolicReductionAdjoint

/-! # A real isometry for a change of section of the radical quotient -/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {N : Module.End ℂ V} {F G P : Submodule ℂ V} {s : Kind}

theorem centralizer_of_map [FiniteDimensional ℂ V] (f : Module.End ℂ V)
    (h : ∀ x y, C.B (f x) (f y) = C.B x y) (hr : Intertwines C.J C.J f)
    (hn : ∀ x, N (f x) = f (N x)) :
    ∃ g, Conjugate C C N N g ∧ ∀ x, g x = f x := by
  have hi : Function.Injective f := ker_eq_bot.mp <| eq_bot_iff.mpr fun x hx ↦
    C.nondegenerate.1 x (fun y ↦ by rw [← h,mem_ker.mp hx,map_zero,LinearMap.zero_apply])
  exact ⟨LinearEquiv.ofInjectiveEndo f hi,⟨⟨rfl,rfl,h,hr⟩,hn⟩,fun x ↦ rfl⟩

def truncatedExp (M : Module.End ℂ V) : Module.End ℂ V :=
  LinearMap.id + M + (2 : ℂ)⁻¹ • (M.comp M)

theorem truncatedExp_apply (M : Module.End ℂ V) (x : V) :
    truncatedExp M x = x + M x + (2 : ℂ)⁻¹ • M (M x) := rfl

theorem truncatedExp_form {M : Module.End ℂ V} (hM : M ∈ C.g)
    (h₃ : ∀ x, M (M (M x)) = 0) (x y : V) :
    C.B (truncatedExp M x) (truncatedExp M y) = C.B x y := by
  have h := hM (M x) (M (M y))
  rw [h₃,map_zero,add_zero] at h
  simp only [truncatedExp_apply,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  linear_combination hM x y + (1/2 : ℂ) * hM (M x) y + (1/2 : ℂ) * hM x (M y) +
    (1/2 : ℂ) * hM (M x) (M y) + (1/4 : ℂ) * h

theorem truncatedExp_central [FiniteDimensional ℂ V] {M : Module.End ℂ V}
    (hM : RealElement C M) (h₃ : ∀ x, M (M (M x)) = 0)
    (hc : ∀ x, N (M x) = M (N x)) :
    ∃ g, Conjugate C C N N g ∧ ∀ x, g x = truncatedExp M x := by
  apply centralizer_of_map _ (truncatedExp_form hM.skew h₃)
  · intro x
    simp only [truncatedExp_apply,map_add,map_smulₛₗ,map_inv₀,map_ofNat]
    rw [hM.real,hM.real,hM.real]
  · intro x
    simp only [truncatedExp_apply,map_add,map_smul,hc]

end BMSZ.Orbit.Parabolic

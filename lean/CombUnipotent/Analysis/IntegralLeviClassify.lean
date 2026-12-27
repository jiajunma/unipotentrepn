import CombUnipotent.Analysis.IntegralLeviPairPower

/-! # Algebraic characters of the complex compact group of a graded classical space -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Graded
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}


open SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

open StringSpace OrthogonalFamily

open scoped Classical
variable {l : ℕ} {A : StringFamily C l} {k : Kind}

namespace Levi
open BMSZ.Analysis.SectionTen.Moment
variable {B : Subgroup (V ≃ₗ[ℂ] V)}
  {χ θ : C.complexK →* ℂ} {p q : C.complexK}
variable {v w z y : V} {a b c : ℂ} (hd : C.d = -1) (hv : C.S v = v) (hw : C.S w = -w)

omit [FiniteDimensional ℂ V] in
include hd in
theorem fixed_plus (p : C.complexK) (h : ∀ v, C.S v = v → p.val v = v) : p = 1 := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change p.val x = x
  obtain ⟨v,w,hv,hw,rfl⟩ := split C x
  rw [map_add,h v hv]
  congr 1
  apply sub_eq_zero.mp
  apply C.nondegenerate.1
  intro y
  obtain ⟨z,u,hz,hu,rfl⟩ := split C y
  have h' := isometry p w z
  rw [h z hz] at h'
  have he : C.S (p.val w) = -p.val w := by rw [grade,hw,map_neg]
  rw [BilinForm.add_right,BilinForm.sub_left,BilinForm.sub_left,h',sub_self,
    minus_zero hd he hu,minus_zero hd hw hu,sub_self,zero_add]

include hd in
theorem general_linear (h : AlgebraicOn χ) : ∃ k : ℤ, χ = powerDet C 1 k := by
  obtain ⟨j,hj⟩ := pair_power hd h
  refine ⟨j,increase (fun p ↦ C.S.eigenspace 1 ⊓ fixed p) ?_⟩
  intro p
  by_cases hp : ∀ v, C.S v = v → p.val v = v
  · left;rw [fixed_plus hd p hp,map_one,map_one]
  push Not at hp
  obtain ⟨x,hx,hn⟩ := hp
  obtain ⟨w,hw,hu,hv,hf⟩ := moving_dual (hx.trans (one_smul ℂ x).symm)
    p (.inl rfl) hn
  rw [hd,mul_one,neg_one_smul] at hw
  have hx' : C.S (p.val x) = p.val x := by rw [grade,hx]
  have hdif : C.S (x-p.val x) = x-p.val x := by rw [map_sub,hx,hx']
  let q := changePair hd hdif hw (pair_relation hu hv)
  have he : q.val (p.val x) = x := by
    rw [pair_plus _ _ _ _ hx',inv_mul_cancel₀ hu,one_smul,add_sub_cancel]
  refine Or.inr ⟨q,hj _ _ _ _ _ _ _,lt_of_le_of_ne ?_ ?_⟩
  · intro y hy
    have hg := (Module.End.mem_eigenspace_iff.mp hy.1).trans (one_smul _ _)
    refine ⟨hy.1,mem_fixed.mpr ?_⟩
    change q.val (p.val y) = y
    rw [mem_fixed.mp hy.2,pair_plus _ _ _ _ hg,hf _ hy.2,mul_zero,zero_smul,add_zero]
  intro h'
  have hxq : x ∈ C.S.eigenspace 1 ⊓ fixed (q*p) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (hx.trans (one_smul _ _).symm),mem_fixed.mpr he⟩
  rw [← h'] at hxq
  exact hn (mem_fixed.mp hxq.2)

theorem classify (h : AlgebraicOn χ) : ∃ j k : ℤ, χ = pairDet C j k ∧
    (C.d = 1 → C.ε = -1 → j = 0 ∧ k = 0) := by
  rcases C.d_cases with hd|hd
  · rcases C.ε_cases with hε|hε
    · obtain ⟨j,k,he⟩ := orthogonal hd hε h
      exact ⟨j,k,he,fun _ h' ↦ (by norm_num [hε] at h')⟩
    refine ⟨0,0,?_,fun _ _ ↦ ⟨rfl,rfl⟩⟩
    rw [symplectic hd hε h]
    apply MonoidHom.ext
    intro p
    change (1:ℂ) = gradeDet C p.val 1 ^ (0:ℤ) * gradeDet C p.val (-1) ^ (0:ℤ)
    rw [zpow_zero,zpow_zero,mul_one]
  obtain ⟨j,hj⟩ := general_linear hd h
  refine ⟨j,0,?_,fun h' _ ↦ by norm_num [hd] at h'⟩
  rw [hj]
  apply MonoidHom.ext
  intro p
  change gradeDet C p.val 1 ^ j = gradeDet C p.val 1 ^ j * gradeDet C p.val (-1) ^ (0:ℤ)
  rw [zpow_zero,mul_one]

end Levi

end BMSZ.ClassicalSpace.PolarOrbit.Graded

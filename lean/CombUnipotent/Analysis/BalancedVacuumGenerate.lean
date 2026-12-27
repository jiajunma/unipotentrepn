import Mathlib.Analysis.Complex.Polynomial.Basic
import CombUnipotent.Analysis.BalancedVacuumCurve
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Generation of the full quaternionic compact group by line rotations -/

noncomputable section
namespace BMSZ.ClassicalSpace.Rotor
open scoped ComplexConjugate
open Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {k : C.realGroup} (hk : k.val ∈ C.compactGroup)

def fixedSpace (k : C.realGroup) := LinearMap.ker (k.val.toLinearMap - 1)

theorem mem_fixed (x : V) : x ∈ fixedSpace k ↔ k.val x = x := by
  rw [fixedSpace, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  rfl

include hk in
theorem move_perp {x : V} (hx : x ∈ LinearMap.range (k.val.toLinearMap - 1)) (u : V)
    (hu : k.val u = u) : C.h x u = 0 := by
  obtain ⟨v,rfl⟩ := hx
  have he := (C.mem_compactGroup.mp hk).2 v u
  rw [hu] at he
  change C.h (k.val v - v) u = 0
  simp only [h, map_sub, LinearMap.sub_apply] at he ⊢
  exact sub_eq_zero.mpr he

variable [FiniteDimensional ℂ V]

include hk in
theorem moved_eigenvector (h : k ≠ 1) :
    ∃ (z : ℂ) (x : V), x ≠ 0 ∧ k.val x = z • x ∧ z ≠ 1 ∧ ‖z‖ = 1 := by
  let U := LinearMap.range (k.val.toLinearMap - 1)
  have hu : Nontrivial U := by
    by_contra hn
    have hs : Subsingleton U := not_nontrivial_iff_subsingleton.mp hn
    refine h (Subtype.ext (LinearEquiv.ext fun x ↦ sub_eq_zero.mp ?_))
    exact congrArg Subtype.val (hs.elim (⟨_,LinearMap.mem_range_self _ x⟩ : U) 0)
  let K := k.val.toLinearMap.restrict (p := U) (q := U) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨k.val x,by
      change k.val (k.val x) - k.val x = k.val (k.val x - x)
      rw [map_sub]⟩)
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue K
  obtain ⟨x,hx,hx'⟩ := hz.exists_hasEigenvector
  have he : k.val x.val = z • x.val :=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hx)
  have hn : x.val ≠ 0 := fun he ↦ hx' (Subtype.ext he)
  refine ⟨z,x.val,hn,he,?_,?_⟩
  · intro hz'
    rw [hz',one_smul] at he
    exact h_ne C hn (move_perp hk x.property x.val he)
  · have hp := (C.mem_compactGroup.mp hk).2 x.val x.val
    rw [he,h_smul',h_smul,← mul_assoc,Complex.conj_mul'] at hp
    have he' : (‖z‖ : ℂ) ^ 2 = 1 :=
      mul_right_cancel₀ (h_ne C hn) (hp.trans (one_mul _).symm)
    have hn' : ‖z‖ ^ 2 = 1 := by exact_mod_cast he'
    nlinarith [norm_nonneg z]

include hk in
theorem moved_rotor (hq : C.ε * C.d = -1) (h : k ≠ 1) :
    ∃ (P : C.Rotor) (z : ℂ), z ≠ 1 ∧ ‖z‖ = 1 ∧ k.val P.x = z • P.x := by
  obtain ⟨z,x,hx,he,hz,hu⟩ := moved_eigenvector hk h
  by_cases hs : C.S x = -x
  · refine ⟨⟨hq,x,hx,-ClassicalSpace.phase C.d,?_⟩,z,hz,hu,he⟩
    rw [C.L_eq_phase_S,hs,smul_neg,neg_smul]
  · have hn : x + C.S x ≠ 0 := fun hh ↦ hs (eq_neg_of_add_eq_zero_left (by rwa [add_comm]))
    refine ⟨⟨hq,x + C.S x,hn,ClassicalSpace.phase C.d,?_⟩,z,hz,hu,?_⟩
    · rw [C.L_eq_phase_S,map_add,C.S_sq,add_comm]
    · have hc := (C.mem_complexK.mp ⟨hk.1.1,hk.2⟩).2 x
      change k.val (x+C.S x) = z • (x+C.S x)
      rw [map_add,← hc,he,map_smul,smul_add]

omit [FiniteDimensional ℂ V] in
include hk in
theorem fixed_of_eigen {z : ℂ} (hz : z ≠ 1) {x : V} (hx : k.val x = z • x)
    {u : V} (hu : k.val u = u) : C.h u x = 0 := by
  have he := (C.mem_compactGroup.mp hk).2 x u
  rw [hx,hu,h_smul] at he
  have hzero : C.h x u = 0 := by
    by_contra hn
    exact hz (mul_right_cancel₀ hn (he.trans (one_mul _).symm))
  rw [← C.h_conj,hzero,map_zero]

omit [FiniteDimensional ℂ V] in
include hk in
theorem strictly_larger (P : C.Rotor) {z : ℂ} (hz : z ≠ 1) (hu : ‖z‖ = 1)
    (he : k.val P.x = z • P.x) :
    fixedSpace k < fixedSpace ((P.point z hu)⁻¹ * k) := by
  have hmem (x : V) : x ∈ fixedSpace ((P.point z hu)⁻¹ * k) ↔ k.val x = P.turn z x := by
    rw [mem_fixed]
    change (P.point z hu).val.symm (k.val x) = x ↔ k.val x = (P.point z hu).val x
    exact (P.point z hu).val.symm_apply_eq
  apply lt_of_le_of_ne
  · intro x hx
    rw [mem_fixed] at hx
    have hj : k.val (C.J P.x) = conj z • C.J P.x := by
      rw [← k.property.2,he,map_smulₛₗ]
    have hne : conj z ≠ 1 := fun h ↦ hz (by simpa using congrArg (starRingEnd ℂ) h)
    rw [hmem,hx,P.turn_apply, project_zero C (fixed_of_eigen hk hz he hx),
      project_zero C (fixed_of_eigen hk hne hj hx),smul_zero,smul_zero,add_zero,add_zero]
  · intro hh
    have hx : P.x ∈ fixedSpace k := by rw [hh,hmem,he,P.turn_self]
    rw [mem_fixed,he] at hx
    exact hz ((smul_left_injective ℂ P.nonzero) (hx.trans (one_smul _ _).symm))

/-- Membership of every line rotation suffices to contain the compact
subgroup. This also handles the eigenvalue −1 without a branch of log. -/
theorem generate (hq : C.ε * C.d = -1) (T : Subgroup C.realGroup)
    (hT : ∀ (P : C.Rotor) θ, P.path θ 1 ∈ T)
    (k : C.realGroup) (hk : k.val ∈ C.compactGroup) : k ∈ T := by
  by_cases h : k = 1
  · rw [h]; exact T.one_mem
  obtain ⟨P,z,hz,hu,he⟩ := moved_rotor hk hq h
  have hp : P.point z hu ∈ T := by
    have hh := hT P z.arg
    have hpoint : P.path z.arg 1 = P.point z hu := by
      unfold path
      simp only [phaseAt_one hu]
    rwa [hpoint] at hh
  have hi := generate hq T hT ((P.point z hu)⁻¹ * k)
    (C.compactGroup.mul_mem (C.compactGroup.inv_mem (P.point_compact z hu)) hk)
  simpa using T.mul_mem hp hi
termination_by finrank ℂ V - finrank ℂ (fixedSpace k)
decreasing_by
  have hlt := Submodule.finrank_lt_finrank_of_lt (strictly_larger hk P hz hu he)
  have hb := Submodule.finrank_le (fixedSpace ((P.point z hu)⁻¹ * k))
  omega

end BMSZ.ClassicalSpace.Rotor

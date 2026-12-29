import CombUnipotent.Orbit.ParabolicKernelForm

/-! # Extension by zero across the specified stable summand in (A.8) -/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {H : ClassicalSpace (U × V × W)} {N : Module.End ℂ V} {A A' : V →ₗ[ℂ] U}
  {T T' : W →ₗ[ℂ] U} {s : Kind}

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

variable {K L : Submodule ℂ W}

namespace WittData
variable (Z : WittData C D H)

omit [FiniteDimensional ℂ V] in
theorem extend_form (hs : RowType C s 0) (hK : Hermitian.Stable Z.right K)
    (hL : Hermitian.Stable Z.right L) (hc : IsCompl K L)
    (B : KernelForm C.ε (orthogonal s) hK.op) :
    ∃ T : W →ₗ[ℂ] U, Intertwines Z.right Z.left T ∧
      (∀ w z, D (T w) z + C.ε * D (T z) w = 0) ∧
      BilinForm.restrict (D.comp T) K = B.form ∧ L ≤ ker T := by
  let p := K.projectionOnto L hc
  have hi : Intertwines Z.right hK.op p := projection_intertwines hK hL hc
  have hr (w z : W) : B.form (p (Z.right w)) (p (Z.right z)) = conj (B.form (p w) (p z)) := by
    rw [← hi,← hi,B.real]
  obtain ⟨T,ht,he⟩ := Z.corner_exists hs (B.form.comp p p) hr
  refine ⟨T,ht,?_,?_,?_⟩
  · intro w z
    rw [he,he]
    exact B.skew (p w) (p z)
  · ext w z
    change D (T w) z = _
    rw [he]
    change B.form (p w) (p z) = _
    rw [show p w = w from Submodule.projectionOnto_apply_left hc w,
      show p z = z from Submodule.projectionOnto_apply_left hc z]
  · intro w hw
    apply mem_ker.mpr
    apply Z.perfect
    intro z
    rw [he]
    change B.form (p w) (p z) = 0
    rw [show p w = 0 from Submodule.projectionOnto_apply_right hc ⟨w,hw⟩,map_zero,LinearMap.zero_apply]

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
include Z in
theorem extend_unique (hc : IsCompl K L) (h : L ≤ ker T) (h' : L ≤ ker T')
    (ht : ∀ w z, D (T w) z + C.ε * D (T z) w = 0)
    (ht' : ∀ w z, D (T' w) z + C.ε * D (T' z) w = 0)
    (hh : BilinForm.restrict (D.comp T) K = BilinForm.restrict (D.comp T') K) : T = T' := by
  have he (w z : W) : D (T w) z = D (T' w) z := by
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (show w ∈ K ⊔ L by rw [hc.sup_eq_top]; trivial)
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (show z ∈ K ⊔ L by rw [hc.sup_eq_top]; trivial)
    have hz := ht x b
    have hz' := ht' x b
    simp only [mem_ker.mp (h hb),mem_ker.mp (h' hb),map_zero,LinearMap.zero_apply,mul_zero,add_zero] at hz hz'
    rw [map_add T,map_add T',mem_ker.mp (h hy),mem_ker.mp (h' hy),add_zero,add_zero,map_add,map_add,hz,hz']
    exact congrArg (· + 0) (LinearMap.congr_fun (LinearMap.congr_fun hh ⟨x,hx⟩) ⟨a,ha⟩)
  ext w
  apply sub_eq_zero.mp
  apply Z.perfect
  intro z
  rw [map_sub,LinearMap.sub_apply,he,sub_self]

end WittData
end BMSZ.Orbit.Parabolic

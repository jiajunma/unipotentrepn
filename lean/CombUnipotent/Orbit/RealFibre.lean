import CombUnipotent.Orbit.RealParabolic
import CombUnipotent.Orbit.LeviRadical

/-! # Recovering (A.4) from the filtration and skewness -/

noncomputable section

namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ W] {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {H : ClassicalSpace (U × V × W)} {N : Module.End ℂ V} {A : V →ₗ[ℂ] U}
  {T : W →ₗ[ℂ] U} {s : Kind} {L : Submodule ℂ V}
  {X Y R : Module.End ℂ (U × V × W)} {M : Set (Module.End ℂ V)}
  {N' : Module.End ℂ V} {l : ℕ} {xs : DualPart}
open SYD

namespace WittData

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem last_zero (Z : WittData C D H) (hx : X ∈ H.g)
    (hu : ∀ u, X (u,0,0) = 0) (x) : (X x).2.2 = 0 := by
  apply Z.dual
  intro u
  have h := hx (u,0,0) x
  rw [hu,map_zero,LinearMap.zero_apply,zero_add,Z.form] at h
  simpa [witt] using h

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] in
theorem fibre_iff (Z : WittData C D H) :
    X ∈ fibre C D H N ↔ RealElement H X ∧ (∀ u, X (u,0,0) = 0) ∧
      ∀ v, X (0,v,0) - (0,N v,0) ∈ axis U V W := by
  constructor
  · rintro ⟨hx,A,T,rfl⟩
    exact ⟨hx,fun u ↦ by simp [assemble],fun v ↦ by simp [assemble,mem_axis]⟩
  rintro ⟨hx,hu,hv⟩
  let A := fst ℂ U (V × W) ∘ₗ X ∘ₗ inr ℂ U (V × W) ∘ₗ inl ℂ V W
  let T := fst ℂ U (V × W) ∘ₗ X ∘ₗ inr ℂ U (V × W) ∘ₗ inr ℂ V W
  have h₁ (v) : X (0,v,0) = (A v,N v,0) := by
    refine Prod.ext rfl ?_
    exact sub_eq_zero.mp (mem_axis.mp (hv v))
  have h₂ (w) : X (0,0,w) = (T w,offDiagonal C D A w,0) := by
    refine Prod.ext rfl (Prod.ext ?_ (Z.last_zero hx.skew hu _))
    apply sub_eq_zero.mp
    apply C.nondegenerate.2
    intro v
    rw [map_sub,offDiagonal_spec]
    have hh := hx.skew (0,v,0) (0,0,w)
    rw [h₁,Z.form,Z.form] at hh
    simpa [witt,sub_neg_eq_add,add_comm] using hh
  refine ⟨hx,A,T,?_⟩
  apply LinearMap.ext
  rintro ⟨u,v,w⟩
  rw [show (u,v,w) = (u,0,0) + (0,v,0) + (0,0,w) by simp,map_add,map_add,hu,h₁,h₂]
  simp [assemble]

end WittData
end BMSZ.Orbit.Parabolic

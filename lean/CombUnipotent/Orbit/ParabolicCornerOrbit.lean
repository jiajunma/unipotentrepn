import CombUnipotent.Orbit.ParabolicDiagonal

/-!
# Recovering the restricted form from an H-conjugacy

The last diagonal factor preserves the kernel in the fixed slice.
The pairing against a second vector over that kernel kills the upper
off-diagonal contribution, so no regularity assumption is needed.
-/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {H : ClassicalSpace (U × V × W)} {N : Module.End ℂ V} {A A' : V →ₗ[ℂ] U}
  {T T' : W →ₗ[ℂ] U} {s : Kind}

namespace Diagonal

variable {Z : WittData C D H} {e : (U × V × W) ≃ₗ[ℂ] (U × V × W)}
  {f : U ≃ₗ[ℂ] U} {g : V ≃ₗ[ℂ] V} {k : W ≃ₗ[ℂ] W} (d : Diagonal Z e f g k)
  {P Q : Parabolic U V W} (h : Conjugate H H P.block Q.block e)
include d h

theorem central (v : V) : Q.N (g v) = g (P.N v) := by
  have he := congrArg (fun a ↦ a.2.1) (h.act (0,v,0))
  simpa [d.middle,d.last] using he

theorem leading (v : V) (hv : P.N v = 0) : Q.A (g v) = f (P.A v) := by
  have he := congrArg Prod.fst (h.act (0,v,0))
  simpa [d.middle,d.last,hv,d.first] using he

theorem kernel (hr : Disjoint (range Q.N) (range Q.S)) (w : W) (hw : w ∈ ker P.S) :
    k w ∈ ker Q.S := by
  let v := (e (0,0,w)).2.1
  have he : Q.N v + Q.S (k w) = 0 := by
    simpa [v,d.last,mem_ker.mp hw,d.first] using
      congrArg (fun a ↦ a.2.1) (h.act (0,0,w))
  exact Submodule.disjoint_def.mp hr (Q.S (k w))
    (show Q.S (k w) ∈ range Q.N from ⟨-v,by rw [map_neg,eq_neg_of_add_eq_zero_left he,neg_neg]⟩)
    ⟨k w,rfl⟩

theorem corner (hr : Disjoint (range Q.N) (range Q.S))
    (hq : Q.Compatible C D) (w : W) (hw : w ∈ ker P.S) (z : W) (hz : z ∈ ker P.S) :
    D (Q.T (k w)) (k z) = D (P.T w) z := by
  have he := h.act (0,0,w)
  have h₁ : Q.A (e (0,0,w)).2.1 + Q.T (k w) = f (P.T w) := by
    simpa [d.last,mem_ker.mp hw,d.first] using congrArg Prod.fst he
  have h₂ : D (Q.A (e (0,0,w)).2.1) (k z) = 0 := by
    have ha := hq.adjoint (e (0,0,w)).2.1 (k z)
    simpa [mem_ker.mp (d.kernel h hr z hz)] using ha
  have h₃ := congrArg (fun u ↦ D u (k z)) h₁
  simpa only [map_add,LinearMap.add_apply,h₂,zero_add,d.pair] using h₃

end Diagonal

/-- The actual general linear orbit on the kernel over the real structure. -/
def CornerOrbit (D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ) {J : W →ₗ⋆[ℂ] W} {K : Submodule ℂ W}
    (hK : Hermitian.Stable J K) (T T' : W →ₗ[ℂ] U) :=
  ∃ k : K ≃ₗ[ℂ] K, Intertwines hK.op hK.op k.toLinearMap ∧
    ∀ w z : K, D (T' (k w)) (k z) = D (T w) z

namespace WittData
variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

variable (Z : WittData C D H)

theorem over_corner (hn : RealElement C N)
    (ha : Intertwines C.J Z.left A)
    (hr : Disjoint (range N) (range (offDiagonal C D A)))
    (hy : RealElement H (assemble C D N A T').block)
    (h : Over H (assemble C D N A T).block (assemble C D N A T').block) :
    CornerOrbit D (Z.off_real ha).ker T T' := by
  obtain ⟨e,he,ha'⟩ := h
  obtain ⟨f,g,k,d⟩ := Z.diagonal he.toPreserves ha'
  let K := ker (offDiagonal C D A)
  let R : K →ₗ[ℂ] K := (k.toLinearMap.comp K.subtype).codRestrict K
    (fun w ↦ d.kernel he hr w.val w.prop)
  have hi : Function.Injective R := fun _ _ h ↦ Subtype.ext (k.injective (congrArg Subtype.val h))
  let r := LinearEquiv.ofBijective R
    ⟨hi,(injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
  exact ⟨r,fun w ↦ Subtype.ext (d.right w),fun w z ↦
    d.corner he hr (Z.compatible hn.skew (Z.raw hy).2.2) w w.prop z z.prop⟩

end WittData
end BMSZ.Orbit.Parabolic

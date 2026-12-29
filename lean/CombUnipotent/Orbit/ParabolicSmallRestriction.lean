import CombUnipotent.Orbit.ParabolicSmallDecomposition

/-! # The restriction and kernel conditions in JAMS (A.11) -/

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

variable {S S' : W →ₗ[ℂ] V} {F G L : Submodule ℂ V} {l : ℕ}

variable {P : Submodule ℂ (KernelQuotient C N)}

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] in
theorem PlaneDecomposition.restriction (h : PlaneDecomposition C N P F G) :
    F ≤ ker A ∧ Function.Bijective (A.domRestrict (radical C.B (ker N) ⊔ G)) ↔
      (ker N).map A = ⊤ ∧ ker N ⊓ ker A = F := by
  let Y := radical C.B (ker N) ⊔ G
  have hl : Y ≤ ker N := h.span ▸ le_sup_right
  constructor
  · rintro ⟨hf,hi,hs⟩
    refine ⟨top_unique ?_,le_antisymm ?_ (le_inf h.le hf)⟩
    · intro x _
      obtain ⟨y,rfl⟩ := hs x
      exact ⟨y,hl y.prop,rfl⟩
    · rintro x ⟨hx,ha⟩
      rw [← h.span] at hx
      obtain ⟨f,hf',y,hy,rfl⟩ := Submodule.mem_sup.mp hx
      have hy' : A y = 0 := by
        simpa only [map_add,mem_ker.mp (hf hf'),zero_add] using (mem_ker.mp ha)
      have he : (⟨y,hy⟩ : Y) = 0 := hi (by rw [map_zero]; exact hy')
      rwa [show y = 0 from congrArg Subtype.val he,add_zero]
  · rintro ⟨hs,hk⟩
    have hf : F ≤ ker A := hk ▸ inf_le_right
    refine ⟨hf,?_,?_⟩
    · intro x y he
      apply Subtype.ext
      apply sub_eq_zero.mp
      have hd : (x : V) - y ∈ Y := Y.sub_mem x.prop y.prop
      apply Submodule.disjoint_def.mp h.separate _ _ hd
      rw [← hk]
      exact ⟨hl hd,mem_ker.mpr (by rw [map_sub];exact sub_eq_zero.mpr he)⟩
    · intro x
      obtain ⟨z,hz,rfl⟩ := show x ∈ (ker N).map A by rw [hs]; trivial
      rw [← h.span] at hz
      obtain ⟨f,hf',y,hy,rfl⟩ := Submodule.mem_sup.mp hz
      exact ⟨⟨y,hy⟩,by rw [map_add,mem_ker.mp (hf hf'),zero_add];rfl⟩

namespace WittData
variable (Z : WittData C D H)

/-- The adjoint with the sign of (A.11). The block uses its negative. -/
def starEntry (S : W →ₗ[ℂ] V) := -(Z.adjointEquiv.symm S)

theorem starEntry_pair (S : W →ₗ[ℂ] V) (v : V) (w : W) :
    D (Z.starEntry S v) w = C.B v (S w) := by
  have he := offDiagonal_spec C D (Z.adjointEquiv.symm S) v w
  rw [Z.adjoint_inverse] at he
  rw [starEntry,LinearMap.neg_apply,map_neg,LinearMap.neg_apply,he]

theorem leading_slice_iff :
    range S ≤ L ↔ C.B.orthogonal L ≤ ker (Z.adjointEquiv.symm S) := by
  have h : C.B.orthogonal (range S) = ker (Z.adjointEquiv.symm S) := by
    have hc : (assemble C D (0 : Module.End ℂ V) (Z.adjointEquiv.symm S) 0).Compatible C D :=
      Z.compatible (by intro x y; simp) (by simp)
    nth_rw 1 [← Z.adjoint_inverse S]
    exact hc.orthogonal_S
  rw [← h]
  refine ⟨fun h ↦ BilinForm.orthogonal_le h,fun h ↦ ?_⟩
  simpa only [BilinForm.orthogonal_orthogonal C.nondegenerate (reflexive C)]
    using (show C.B.orthogonal (C.B.orthogonal (range S)) ≤ C.B.orthogonal (C.B.orthogonal L) from
      BilinForm.orthogonal_le h)

end WittData
end BMSZ.Orbit.Parabolic

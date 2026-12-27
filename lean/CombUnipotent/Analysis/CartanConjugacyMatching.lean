import CombUnipotent.Analysis.CartanConjugacy

/-!
# Matching an eigenvector in the kernel to one in the cokernel
-/

noncomputable section
namespace BMSZ.Analysis.Polar.Conjugacy

open RootDensity ClassicalSpace Module Module.End

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (C : ClassicalSpace V)

def Similar (A D : End ℂ V) : Prop :=
  ∃ T : V ≃ₗ[ℂ] V, ∀ x, T (A x) = D (T x)

omit [FiniteDimensional ℂ V] in
theorem Similar.symm {A D : End ℂ V} (h : Similar A D) : Similar D A := by
  obtain ⟨T,hT⟩ := h
  refine ⟨T.symm, fun x ↦ T.injective ?_⟩
  rw [T.apply_symm_apply,hT,T.apply_symm_apply]

omit [FiniteDimensional ℂ V] in
theorem Similar.finrank_eq {A D : End ℂ V} (h : Similar A D) (r : ℂ) :
    finrank ℂ (A.eigenspace r) = finrank ℂ (D.eigenspace r) := by
  obtain ⟨T,hT⟩ := h
  have he : A.eigenspace r = (D.eigenspace r).comap T.toLinearMap := by
    ext x
    rw [Submodule.mem_comap,mem_eigenspace_iff,mem_eigenspace_iff,
      LinearEquiv.coe_toLinearMap,← hT,← map_smul,T.injective.eq_iff]
  rw [he]
  exact (T.ofSubmodule' (D.eigenspace r)).finrank_eq

theorem adj_adj (p : End ℂ V) : adj C (adj C p) = p := by
  ext x
  apply h_ext C
  intro y
  rw [adj_left,adj_right]

theorem matching {A D p : End ℂ V} (h : Similar A D)
    (ha : Symmetric C A) (hd : Symmetric C D)
    (hp : ∀ v, p (A v) = D (p v)) {r : ℂ} {x : V}
    (hx : x ≠ 0) (hk : p x = 0) (he : A x = r • x) :
    ∃ y : V, y ≠ 0 ∧ adj C p y = 0 ∧ D y = r • y := by
  let _ : NormedAddCommGroup V := C.polarInner.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore C.polarInner.toCore
  let f : A.eigenspace r →ₗ[ℂ] D.eigenspace r :=
    p.restrict fun v hv ↦ mem_eigenspace_iff.mpr
      (by rw [← hp,mem_eigenspace_iff.mp hv,map_smul])
  have hns : LinearMap.range f ≠ ⊤ := by
    intro hc
    have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (h.finrank_eq r)).mpr (LinearMap.range_eq_top.mp hc)
    have hz : (⟨x,mem_eigenspace_iff.mpr he⟩ : A.eigenspace r) = 0 := by
      exact hi (by rw [map_zero]; exact Subtype.ext hk)
    exact hx (congrArg Subtype.val hz)
  obtain ⟨y,hy,hny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.orthogonal_eq_bot_iff.mp hns)
  have hy' : D y = r • y.val := mem_eigenspace_iff.mp y.property
  refine ⟨y,fun h' ↦ hny (Subtype.ext h'),?_,hy'⟩
  have hyA : adj C p y.val ∈ A.eigenspace r := mem_eigenspace_iff.mpr (by
    rw [← adj_intertwines C ha hd hp,hy',map_smul])
  by_contra hv
  have hq := (Submodule.mem_orthogonal _ _).mp hy _ (LinearMap.mem_range_self f ⟨_,hyA⟩)
  change C.h y.val (p (adj C p y.val)) = 0 at hq
  exact hnz C hv ((adj_left C _ _ _).trans hq)

/-- If a symmetric intertwiner has no unmatched eigendirection
outside eigenvalue one, its entire kernel is fixed. -/
theorem fixed {A D p : End ℂ V} (ha : Symmetric C A)
    (hp : ∀ v, p (A v) = D (p v))
    (h : ∀ (r : ℝ) (x : V), x ≠ 0 → p x = 0 → A x = (r : ℂ) • x → r = 1)
    (x : V) (hx : p x = 0) : A x = x := by
  let _ : NormedAddCommGroup V := C.polarInner.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore C.polarInner.toCore
  let f : End ℂ (LinearMap.ker p) := A.restrict (fun v hv ↦ by
    rw [LinearMap.mem_ker,hp,LinearMap.mem_ker.mp hv,map_zero])
  have hf : f.IsSymmetric := fun v w ↦ (ha w v).symm
  let b := (hf.eigenvectorBasis rfl).toBasis
  have hid : f = LinearMap.id := by
    apply b.ext
    intro i
    have he : f (b i) = ((hf.eigenvalues rfl i : ℝ) : ℂ) • b i :=
      hf.apply_eigenvectorBasis rfl i
    have hr := h _ (b i).val (fun hz ↦ b.ne_zero i (Subtype.ext hz)) (b i).property
      (congrArg Subtype.val he)
    rw [he,hr,Complex.ofReal_one,one_smul]
    rfl
  exact congrArg Subtype.val (DFunLike.congr_fun hid (⟨x,hx⟩ : LinearMap.ker p))

end BMSZ.Analysis.Polar.Conjugacy

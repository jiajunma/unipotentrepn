import CombUnipotent.Analysis.OpenCellEstimate

/-!
# Passing from pure tensors to the quotient by the left kernel

No normability assumption is needed. The two dense spans model the images
of pure tensors in the completed tensor products.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell

variable {U V A D : Type*} [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
  [AddCommGroup D] [Module ℂ D] [TopologicalSpace D]
  {P : U →ₗ[ℂ] V →ₗ[ℂ] ℂ} {Q : A →ₗ[ℂ] D →ₗ[ℂ] ℂ}
  {L : U →L[ℂ] A} {R : V →L[ℂ] D}

/-- The identity on the dense sets of generators extends by separate continuity. -/
theorem extend_pairing {s : Set U} {t : Set V}
    (hs : Dense (Submodule.span ℂ s : Set U)) (ht : Dense (Submodule.span ℂ t : Set V))
    (hp : Continuous (fun p : U × V ↦ P p.1 p.2))
    (hq : Continuous (fun p : A × D ↦ Q p.1 p.2))
    (he : ∀ u ∈ s, ∀ v ∈ t, P u v = Q (L u) (R v)) :
    ∀ u v, P u v = Q (L u) (R v) := by
  have h (u : U) (hu : u ∈ s) : ∀ v, P u v = Q (L u) (R v) := by
    let a : V →L[ℂ] ℂ := ⟨P u,hp.comp (continuous_const.prodMk continuous_id)⟩
    let b : V →L[ℂ] ℂ := ⟨(Q (L u)).comp R.toLinearMap,
      hq.comp (continuous_const.prodMk R.continuous)⟩
    have hab : a = b := ContinuousLinearMap.ext_on ht (fun _ hv ↦ he u hu _ hv)
    exact fun v ↦ DFunLike.congr_fun hab v
  intro u v
  let a : U →L[ℂ] ℂ := ⟨P.flip v,hp.comp (continuous_id.prodMk continuous_const)⟩
  let b : U →L[ℂ] ℂ := ⟨(Q.flip (R v)).comp L.toLinearMap,
    hq.comp (L.continuous.prodMk continuous_const)⟩
  have hab : a = b := ContinuousLinearMap.ext_on hs (fun _ hu ↦ h _ hu v)
  exact DFunLike.congr_fun hab u

omit [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace A] [TopologicalSpace D] in
/-- Right surjectivity and left nondegeneracy determine the exact kernel. -/
theorem left_kernel {l : U →ₗ[ℂ] A} {r : V →ₗ[ℂ] D}
    (he : ∀ u v, P u v = Q (l u) (r v))
    (hr : Function.Surjective r) (hq : ∀ a, (∀ d, Q a d = 0) → a = 0) :
    P.ker = l.ker := by
  ext u
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro h
    apply hq
    intro d
    obtain ⟨v,rfl⟩ := hr d
    rw [← he,h]
    rfl
  · intro h
    ext v
    rw [he,h,map_zero]
    rfl

/-- An open surjection induces the topological quotient by its computed kernel. -/
theorem quotient_exact {K : Submodule ℂ U} (hk : K = L.toLinearMap.ker)
    (hs : Function.Surjective L) (ho : IsOpenMap L) :
    ∃ e : (U ⧸ K) ≃L[ℂ] A, ∀ u, e (K.mkQ u) = L u := by
  subst K
  let e := L.toLinearMap.quotKerEquivOfSurjective hs
  have he (u : U) : e (L.toLinearMap.ker.mkQ u) = L u :=
    LinearMap.quotKerEquivOfSurjective_apply_mk _ hs _
  have hec : Continuous e := by
    apply L.toLinearMap.ker.isQuotientMap_mkQ.continuous_iff.mpr
    exact (show e ∘ L.toLinearMap.ker.mkQ = L from funext he).symm ▸ L.continuous
  have hei : Continuous e.symm := by
    apply (ho.isQuotientMap L.continuous hs).continuous_iff.mpr
    have h : e.symm ∘ L = L.toLinearMap.ker.mkQ := by
      funext u
      exact (congrArg e.symm (he u).symm).trans (e.symm_apply_apply _)
    rw [h]
    exact L.toLinearMap.ker.continuous_mkQ
  exact ⟨⟨e,hec,hei⟩,he⟩

/-- The quotient in Lemma 7.6 after the integral computation on pure tensors. -/
theorem quotient_of_generators {s : Set U} {t : Set V}
    (hs : Dense (Submodule.span ℂ s : Set U)) (ht : Dense (Submodule.span ℂ t : Set V))
    (hp : Continuous (fun p : U × V ↦ P p.1 p.2))
    (hq : Continuous (fun p : A × D ↦ Q p.1 p.2))
    (he : ∀ u ∈ s, ∀ v ∈ t, P u v = Q (L u) (R v))
    (hr : Function.Surjective R) (hn : ∀ a, (∀ d, Q a d = 0) → a = 0)
    (hl : Function.Surjective L) (ho : IsOpenMap L) :
    ∃ e : (U ⧸ P.ker) ≃L[ℂ] A, ∀ u, e (P.ker.mkQ u) = L u := by
  have h := extend_pairing hs ht hp hq he
  have hk := left_kernel (l := L.toLinearMap) (r := R.toLinearMap) (P := P) (Q := Q) h hr hn
  exact quotient_exact hk hl ho

end BMSZ.Analysis.OpenCell

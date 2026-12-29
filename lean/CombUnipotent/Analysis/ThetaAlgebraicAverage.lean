import CombUnipotent.Analysis.ThetaSmallWords
import CombUnipotent.Analysis.NativeSeparation

/-!
# Compact averages on the underlying algebraic module

Interpolate on the orbit of the given vector. An algebraic functional
tests its average, even if the functional is discontinuous on the
ambient space.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.HarishChandra

open Module LinearMap MeasureTheory QuotientDual StarExact StarExact.Decay BMSZ.Analysis.SectionTen.Moment
open Moment.OrbitFibre.Covariants

variable {E K G X Y : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [Group K] [Group G] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] {i : K →* G} {π : G →* (E →L[ℂ] E)}

theorem extend_dual (q : X →ₗ[ℂ] Y) (hq : Function.Injective q) (L : Dual ℂ X) :
    ∃ M : Dual ℂ Y, ∀ x, M (q x) = L x := by
  obtain ⟨s,hs⟩ := LinearMap.exists_leftInverse_of_injective q (LinearMap.ker_eq_bot.mpr hq)
  exact ⟨L.comp s,fun x ↦ congrArg L (DFunLike.congr_fun hs x)⟩

omit [IsTopologicalAddGroup E] in
theorem continuous_test [SeparatingDual ℂ E] (S : Submodule ℂ E) [FiniteDimensional ℂ S]
    (L : Dual ℂ E) : ∃ M : E →L[ℂ] ℂ, ∀ x ∈ S, M x = L x := by
  let R : (E →L[ℂ] ℂ) →ₗ[ℂ] Dual ℂ S :=
    ⟨⟨fun M ↦ M.toLinearMap.comp S.subtype,fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩
  have h : L.comp S.subtype ∈ LinearMap.range R := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro f hf
    obtain ⟨x,rfl⟩ := (Module.evalEquiv ℂ S).surjective f
    have hx : (x : E) = 0 := by
      apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
      intro M
      rw [map_zero]
      exact ((LinearMap.range R).mem_dualAnnihilator _).mp hf (R M) ⟨M,rfl⟩
    change L x = 0
    rw [hx,map_zero]
  obtain ⟨M,hm⟩ := h
  exact ⟨M,fun x hx ↦ DFunLike.congr_fun hm ⟨x,hx⟩⟩

def action (i : K →* G) (π : G →* (E →L[ℂ] E)) : K →* Module.End ℂ E where
  toFun k := (π (i k)).toLinearMap
  map_one' := by rw [map_one,map_one];rfl
  map_mul' a b := by rw [map_mul,map_mul];rfl

theorem action_apply (k : K) (x : E) : action i π k x = π (i k) x := rfl

variable [TopologicalSpace K] [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]
  [PolynormableSpace ℂ E] [T2Space E] {dk : Measure K} [dk.IsInvInvariant]

theorem algebraic_average (ha : Admissible dk i π)
    {κ : K → ℂ} (hc : Continuous κ) (hf : FiniteKernel κ) :
    ∃ S : Submodule ℂ E, FiniteDimensional ℂ S ∧ ∀ x ∈ finiteSpace i π,
      ∃ y ∈ S, y ∈ orbit (action i π) x ∧ ∀ L : Dual ℂ E,
        L y = ∫ k, κ k * L (π (i k) x) ∂dk := by
  have := separating (X := E)
  obtain ⟨S,hS,h⟩ := ha _ (hc.comp continuous_inv) (inverse_kernel hf)
  refine ⟨S,hS,?_⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := h x
  have hm (P : E →L[ℂ] ℂ) : P y = ∫ k, κ k * P (π (i k) x) ∂dk := by
    rw [he,← integral_inv_eq_self (fun k ↦ κ k * P (π (i k) x)) dk]
    simp only [map_inv,Function.comp_apply]
  let W := orbit (action i π) x
  have : FiniteDimensional ℂ W := hx
  have hw (k : K) : π (i k) x ∈ W := mem_orbit (action i π) k x
  have hy' : y ∈ W := by
    apply test_mem
    intro P hp
    rw [hm]
    simp only [fun k ↦ hp _ (hw k),mul_zero,integral_zero]
  refine ⟨y,hy,hy',fun L ↦ ?_⟩
  obtain ⟨P,hp⟩ := continuous_test W L
  rw [← hp y hy',hm]
  simp only [fun k ↦ hp _ (hw k)]

variable {V J : Type} [AddCommGroup V] [Module ℂ V] {P : Paths V G J}
  {D : Differential P π}

theorem dcc_of_kernel (ha : Admissible dk i π)
    {κ : K → ℂ} (hc : Continuous κ) (hf : FiniteKernel κ)
    (h : ∀ N M : Parts (π := π) i D, N < M → ∃ x ∈ M.val, ∃ L : Dual ℂ E,
      (∀ y ∈ N.val, L y = 0) ∧ (∫ k, κ k * L (π (i k) x) ∂dk) ≠ 0) :
    WellFounded ((· < ·) : Parts (π := π) i D → _ → Prop) := by
  obtain ⟨S,hS,hs⟩ := algebraic_average ha hc hf
  let T (M : Parts (π := π) i D) := M.val.comap S.subtype
  apply (InvImage.wf (fun M ↦ finrank ℂ (T M)) (wellFounded_lt (α := ℕ))).mono
  intro N M hnm
  apply Submodule.finrank_lt_finrank_of_lt (s := T N) (t := T M)
  refine lt_iff_le_not_ge.mpr ⟨Submodule.comap_mono hnm.le,?_⟩
  intro hmn
  obtain ⟨x,hx,L,hL,hn⟩ := h N M hnm
  obtain ⟨y,hy,hw,he⟩ := hs x (M.prop.1 hx)
  have hg : orbit (action i π) x ≤ M.val := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact M.prop.2.1 k x hx
  exact hn ((he L).symm.trans (hL y (hmn (show (⟨y,hy⟩ : S) ∈ T M from hg hw))))

end BMSZ.Analysis.SectionTen.HarishChandra

import CombUnipotent.Analysis.NativeTypeIntegral
import CombUnipotent.Analysis.IntegralFockPull

/-!
# Recovering the compact polynomial action from the analytic action

Normalize by the actual vacuum scalar and use one and the same
injective polynomial map to prove the group law and continuity. The
argument for continuity uses only finite-dimensional interpolation.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock

open Module MvPolynomial
open scoped Classical

variable {K X E ι : Type} [Group K] [TopologicalSpace K]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [SeparatingDual ℂ X]
  [AddCommGroup E] [Module ℂ E]

omit [Group K] in
theorem FiniteMap.of_embedding {f : K → E} (S : Submodule ℂ E) [FiniteDimensional ℂ S]
    (hs : ∀ k, f k ∈ S) (φ : E →ₗ[ℂ] X) (hi : Function.Injective φ)
    (hc : Continuous fun k ↦ φ (f k)) : FiniteMap f := by
  apply FiniteMap.of_finite S hs
  intro L
  let R : (X →L[ℂ] ℂ) →ₗ[ℂ] Dual ℂ S :=
    { toFun := fun P ↦ (P.toLinearMap.comp φ).comp S.subtype
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have h : L.comp S.subtype ∈ LinearMap.range R := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro t ht
    obtain ⟨x, rfl⟩ := (Module.evalEquiv ℂ S).surjective t
    have hx : φ x = 0 := by
      apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
      intro P
      rw [map_zero]
      exact ((LinearMap.range R).mem_dualAnnihilator _).mp ht (R P) ⟨P, rfl⟩
    change L x.val = 0
    rw [hi (hx.trans (map_zero φ).symm), map_zero]
  obtain ⟨P, hP⟩ := h
  have he (k) : L (f k) = P (φ (f k)) := (DFunLike.congr_fun hP ⟨f k, hs k⟩).symm
  simp_rw [he]
  exact P.continuous.comp hc

variable (π : K →* (X →L[ℂ] X)) (hc : ∀ x, Continuous fun k ↦ π k x)
  {x : X} (hx : x ≠ 0) {c : K → ℂ} (hv : ∀ k, π k x = c k • x)

include hx hv hc in
theorem vacuum_character : ∃ χ : K →* ℂ, Continuous χ ∧ ∀ k, χ k = c k := by
  have h₁ := hv 1
  rw [map_one] at h₁
  have one : c 1 = 1 := smul_left_injective ℂ hx (h₁.symm.trans (one_smul ℂ x).symm)
  have mul (a b) : c (a*b) = c a * c b := by
    apply smul_left_injective ℂ hx
    dsimp only
    rw [← hv, map_mul, mul_comm (c a), mul_smul]
    change π a (π b x) = _
    rw [hv, map_smul, hv]
  obtain ⟨P, hP⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hx
  have he (k) : c k = P (π k x) / P x := by
    rw [hv, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ hP]
  refine ⟨⟨⟨c, one⟩, mul⟩, ?_, fun _ ↦ rfl⟩
  change Continuous c
  rw [show c = (fun k ↦ P (π k x) / P x) from funext he]
  exact (P.continuous.comp (hc x)).div_const _

variable [ContinuousInv K] [ContinuousSMul ℂ X] [Fintype ι] (φ : Pol ι →ₗ[ℂ] X) (hi : Function.Injective φ)
  (q : K → Module.End ℂ (ι → ℂ))
  (he : ∀ k p, π k (φ p) = c k • φ (aeval (variablePull (q k)) p))

include hc hi he in
theorem vacuum_motion :
    ∃ (χ : K →* ℂ) (r : PolynomialMotion K ι), Continuous χ ∧
      (∀ k p, π k (φ p) = χ k • φ (r.op k p)) ∧
      ∀ k z p, eval z (r.op k p) = eval (q k z) p := by
  let B (k) := (aeval (R := ℂ) (variablePull (q k))).toLinearMap
  have h₁ : φ 1 ≠ 0 := fun h ↦ one_ne_zero (hi (h.trans (map_zero φ).symm))
  obtain ⟨χ, hχ, h⟩ := vacuum_character π hc h₁ (c := c) (fun k ↦ by
    simpa only [map_one] using he k 1)
  have hh (k p) : π k (φ p) = χ k • φ (B k p) := by rw [h]; exact he k p
  have inv (k) : χ k⁻¹ * χ k = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have deg (k) : Degree (B k) := degree_of_pull (q := q k) (c := 1)
    (fun z p ↦ (pull_eval _ _ _).trans (one_mul _).symm)
  refine ⟨χ, ⟨⟨B, ?_, ?_⟩, fun k p u ↦ map_mul (aeval (variablePull (q k))) p u,
    deg⟩, hχ, hh, fun k z p ↦ pull_eval _ _ _⟩
  · intro k l p
    apply hi
    apply smul_right_injective X (show χ (k*l) ≠ 0 by
      intro hz
      have := inv (k*l)
      rw [hz, mul_zero] at this
      exact zero_ne_one this)
    dsimp only
    rw [← hh, map_mul, map_mul, mul_comm (χ k), mul_smul]
    change π k (π l (φ p)) = _
    rw [hh, map_smul, hh]
  intro p
  let S := restrictTotalDegree ι ℂ p.totalDegree
  have hb (k) : B k p ∈ S := by
    rw [← decompose p, map_sum]
    refine S.sum_mem fun m hm ↦ (mem_restrictTotalDegree _ _ _).mpr ?_
    exact (slot_degree (adapted _ (deg k) (part m p))).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hm))
  apply FiniteMap.of_embedding S hb φ hi
  have eq (k) : φ (B k p) = χ k⁻¹ • π k (φ p) := by
    rw [hh, smul_smul, inv, one_smul]
  simp_rw [eq]
  exact (hχ.comp continuous_inv).smul (hc _)

end BMSZ.Analysis.SectionTen.Moment.Fock

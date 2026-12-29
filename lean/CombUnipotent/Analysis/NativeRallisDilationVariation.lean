import CombUnipotent.Analysis.NativeRallisDilationSides

/-! # Displacement from a compact stabilizer controls variation -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Dilation
open Filter Topology MeasureTheory
open scoped Classical

open OpenCell OpenCell.Compact
variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K]
  {S : Subgroup K} {χ : S → ℂ} {D : Finset (ℝ → K)}
  {f g : C(K,ℂ)} {d : ℝ → K} {a : ℝ}
variable {A : Type*} [NormedRing A] {T : K →* A}

/-- For sufficiently small displacement, one may correct the compact
element by the stabilizer, with matrix error linear in the displacement. -/
def Displacement (T : K →* A) (S : Subgroup K) (δ : K → ℝ) : Prop :=
  ∀ U ∈ 𝓝 (1:K), ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ k, δ k < ε →
    ∃ m : S, k⁻¹*m.val ∈ U ∧ ‖T (k⁻¹*m.val) - 1‖ ≤ C * δ k

variable {b : C(K,ℂ)} {B : ℝ}

omit [IsTopologicalGroup K] in
theorem near_difference (hb : ∀ m : S, b m.val = χ m⁻¹)
    (hf : Covariant χ f) (k z : K) (m : S) :
    ‖b k * f z - f (k⁻¹*z)‖ ≤ ‖b (k*(k⁻¹*m.val)) - b k‖ * ‖f‖ +
      ‖f ((k⁻¹*m.val)*(m.val⁻¹*z)) - f (m.val⁻¹*z)‖ := by
  have he : f (m.val⁻¹*z) = b m.val * f z := by rw [hb]; exact hf m⁻¹ z
  rw [mul_inv_cancel_left,mul_assoc k⁻¹,mul_inv_cancel_left]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f (m.val⁻¹*z)) _).trans ?_
  rw [norm_sub_rev (f (m.val⁻¹*z)) (f (k⁻¹*z))]
  apply add_le_add_left
  rw [he,← sub_mul,norm_mul,norm_sub_rev]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)

omit [IsTopologicalGroup K] in
theorem far_difference (hf : ‖f‖ ≤ a) (k z : K) :
    ‖b k * f z - f (k⁻¹*z)‖ ≤ (‖b‖+1) * a := by
  rw [add_mul,one_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((f.norm_coe_le_norm _).trans hf))
  rw [norm_mul]
  exact mul_le_mul (b.norm_coe_le_norm _) ((f.norm_coe_le_norm _).trans hf)
    (norm_nonneg _) (norm_nonneg _)

theorem Displacement.variation {δ : K → ℝ} {C : ℝ}
    (h : Displacement T S δ) (hδ₀ : ∀ k, 0 ≤ δ k) (hc : Continuous T) (hC : 0 ≤ C)
    (ht : MatrixBound T D C) (hs : Slope D b B) (hb : ∀ m : S, b m.val = χ m⁻¹) :
    ∃ A : ℝ, 0 ≤ A ∧ Variation χ D b δ A := by
  obtain ⟨P,hP,hp⟩ := ht.sides hc hC
  obtain ⟨Q,ε,hQ,hε,hq⟩ := h _ hp
  have hB := hs.1
  let M := max (P*Q*(B+1)) ((‖b‖+1)/ε)
  refine ⟨M,by unfold M; positivity,?_⟩
  intro f a hf k z
  have ha := hf.slope.1
  by_cases hδ : δ k < ε
  · obtain ⟨m,hu,hv⟩ := hq k hδ
    have h₁ := (hu hs k).1
    have h₂ := (hu hf.slope (m.val⁻¹*z)).2
    refine (near_difference hb hf.zero.1 k z m).trans ?_
    have hδ' := hδ₀ k
    have h₃ := mul_le_mul_of_nonneg_left hv hP
    refine (add_le_add
      (mul_le_mul (h₁.trans (mul_le_mul_of_nonneg_right h₃ hB)) hf.zero.2
        (norm_nonneg _) (by positivity))
      (h₂.trans (mul_le_mul_of_nonneg_right h₃ ha))).trans ?_
    calc
      _ = δ k * (P*Q*(B+1)*a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_left _ _) ha) hδ'
  have he := le_of_not_gt hδ
  refine (far_difference hf.zero.2 k z).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ ha
  exact ((div_le_iff₀' hε).mp (le_max_right _ _ : (‖b‖+1)/ε ≤ M)).trans
    (mul_le_mul_of_nonneg_right he (by positivity))

end BMSZ.Analysis.StarExact.Dilation

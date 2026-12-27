import CombUnipotent.Theory.GLPrincipalIntegral

/-! # The positive principal series has the inducing character as an actual quotient -/

noncomputable section

namespace BMSZ.Theory.GLPrincipal
open scoped Classical ComplexConjugate
open MeasureTheory

open GLUnitary (FromCharacter line)
open FineExterior (Extends RightFinite)

variable {G : Type} [Group G] [TopologicalSpace G] {B : Subgroup G}
    {χ : G →* ℂ} {X : Action G}

omit [TopologicalSpace G] in
/-- The compact restriction of any character is right finite. -/
theorem finite_character (K : Subgroup G) (χ : G →* ℂ) :
    RightFinite (fun k : K ↦ χ (k : G)) := by
  let f : K → ℂ := fun k ↦ χ k
  refine ⟨Submodule.span ℂ {f},Module.Finite.span_of_finite ℂ (Set.finite_singleton f),?_⟩
  intro k
  apply Submodule.mem_span_singleton.mpr
  refine ⟨χ k,?_⟩
  ext x
  change χ k * χ x = χ ((x : G)*k)
  rw [map_mul,mul_comm]

namespace Data
variable (D : Data B χ X)

/-- Only smooth extension of right finite sections in the compact
picture is needed to construct a preimage of one. -/
def Full : Prop :=
  Extends D.model D.model.K.subtype
    (Subgroup.inclusion (inf_le_right : B ⊓ D.model.K ≤ D.model.K))
    (fun h ↦ χ h.val)

/-- Equivalently one may use the original normalized inducing character
on the compact intersection, with a continuous modulus there. -/
theorem full_of_normalized [CompactSpace ↥(B ⊓ D.model.K : Subgroup G)]
    (hc : Continuous (D.model.split.δ.comp
      (Subgroup.inclusion (inf_le_left : B ⊓ D.model.K ≤ B))))
    (he : Extends D.model D.model.K.subtype
      (Subgroup.inclusion (inf_le_right : B ⊓ D.model.K ≤ D.model.K))
      (fun h ↦ D.parameter (Subgroup.inclusion inf_le_left h))) : D.Full := by
  let j := Subgroup.inclusion (inf_le_left : B ⊓ D.model.K ≤ B)
  have eq : (fun h ↦ D.parameter (j h)) = (fun h ↦ χ h.val) := by
    funext h
    have hm : D.model.split.δ (j h) = 1 :=
      FineExterior.modulus _ (fun x ↦ D.model.split.positive (j x)) hc h
    rw [D.positive,hm,Real.sqrt_one,Complex.ofReal_one,one_mul]
    rfl
  unfold Full
  rw [← eq]
  exact he

/-- Compact evaluation of a preimage before adjusting the total Haar mass. -/
theorem has_character (h : D.Full) :
    ∃ v, ∀ k : D.model.K, D.model.sections.realize v k = χ k := by
  refine h (fun k ↦ χ k) (D.continuous.comp continuous_subtypeVal)
    (finite_character _ _) ?_
  intro u x
  exact map_mul χ u.val x.val

/-- The integral on this section is the positive volume of the compact group. -/
theorem value {v : X.V} (hv : ∀ k : D.model.K, D.model.sections.realize v k = χ k) :
    D.integral v = (D.model.dk.real Set.univ : ℂ) := by
  have he (k : D.model.K) : D.coeff v k = 1 := by
    rw [coeff,hv]
    exact inv_mul_cancel₀ (χ.toHomUnits (k : G)).ne_zero
  change (∫ k, D.coeff v k ∂D.model.dk) = _
  simp [he,integral_const,Complex.real_smul]

theorem onto (h : D.Full) : Function.Surjective D.integral := by
  obtain ⟨v,hv⟩ := D.has_character h
  have hn : D.integral v ≠ 0 := by
    rw [D.value hv]
    exact_mod_cast measureReal_univ_ne_zero (μ := D.model.dk)
  intro z
  exact ⟨(z / D.integral v) • v,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hn]⟩

/-- A continuous linear section, without a claim of equivariance. -/
def rightInverse (h : D.Full) : ℂ →L[ℂ] X.V :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (D.onto h 1).choose

theorem integral_rightInverse (h : D.Full) (z : ℂ) : D.integral (D.rightInverse h z) = z := by
  change D.integral (z • (D.onto h 1).choose) = z
  rw [map_smul,(D.onto h 1).choose_spec,smul_eq_mul,mul_one]

/-- A continuous, open, equivariant surjection of the given representations. -/
theorem quotient (h : D.Full) : X.Quotient (line χ) :=
  ⟨D.integral,D.integral_act,D.onto h,
    D.integral.toLinearMap.isOpenMap_of_finiteDimensional (D.onto h)⟩

end Data

end BMSZ.Theory.GLPrincipal

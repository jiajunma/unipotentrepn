import CombUnipotent.Theory.FineExteriorSections

/-! # A compact integral on the positive principal series of a character -/

noncomputable section

namespace BMSZ.Theory.GLPrincipal
open scoped Classical ComplexConjugate
open MeasureTheory

open GLUnitary (FromCharacter line)
open FineExterior (Extends RightFinite)

variable {G : Type} [Group G] [TopologicalSpace G] {B : Subgroup G}
    {χ : G →* ℂ} {X : Action G}

/-- Normalized induction of the restriction of a character, with the
positive half-modulus as additional inducing parameter. -/
structure Data (B : Subgroup G) (χ : G →* ℂ) (X : Action G) where
  parameter : B →* ℂ
  model : FromCharacter B parameter X
  continuous : Continuous χ
  positive : ∀ b, parameter b = (Real.sqrt (model.split.δ b) : ℂ) * χ b

namespace Data
variable (D : Data B χ X)

/-- Untwist on the compact group before integrating. -/
def coeff (v : X.V) (k : D.model.K) : ℂ :=
  (χ (k : G))⁻¹ • D.model.sections.realize v k

theorem joint : Continuous fun x : X.V × D.model.K ↦ D.coeff x.1 x.2 := by
  have hc : Continuous fun x : X.V × D.model.K ↦ χ (x.2 : G) :=
    D.continuous.comp (continuous_subtypeVal.comp continuous_snd)
  have he : Continuous fun x : X.V × D.model.K ↦
      (D.model.sections.realize x.1 x.2 : ℂ) := D.model.sections.restriction.joint
  exact (hc.inv₀ (fun x ↦ (χ.toHomUnits _).ne_zero)).mul he

theorem continuous_coeff (v : X.V) : Continuous (D.coeff v) :=
  D.joint.comp (f := fun k : D.model.K ↦ (v,k)) (continuous_const.prodMk continuous_id)

theorem integrable (v : X.V) : Integrable (D.coeff v) D.model.dk :=
  (D.continuous_coeff v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Compact integration is continuous in the original section topology. -/
def integral : X.V →L[ℂ] ℂ where
  toFun v := ∫ k, D.coeff v k ∂D.model.dk
  map_add' v w := by
    have h (k : D.model.K) : D.coeff (v+w) k = D.coeff v k + D.coeff w k := by
      rw [coeff,coeff,coeff,map_add,add_apply]
      exact smul_add _ _ _
    simp only [h]
    exact integral_add (D.integrable v) (D.integrable w)
  map_smul' c v := by
    have h (k : D.model.K) : D.coeff (c • v) k = c * D.coeff v k := by
      rw [coeff,coeff,map_smul,smul_apply]
      let z : ℂ := D.model.sections.realize v k
      exact mul_left_comm (χ (k : G))⁻¹ c z
    simp only [h,integral_const_mul]
    rfl
  cont := by
    rw [← continuousOn_univ]
    apply continuousOn_integral_of_compact_support
      (f := fun v k ↦ D.coeff v k) (isCompact_univ (X := D.model.K))
    · exact D.joint.continuousOn
    · intro _ k _ hk
      exact (hk (Set.mem_univ k)).elim

/-- Translation gives the full Jacobian. Each of the two half-moduli
contributes one square root. -/
theorem translate (g : G) (v : X.V) (k : D.model.K) :
    D.coeff (X.act g v) k = (Complex.normSq (D.model.sections.picture.j g k) : ℂ) *
      (χ g * D.coeff v (D.model.sections.picture.κ g k)) := by
  let b := D.model.split.q (k * g)
  let u := D.model.split.κ (k * g)
  have he : χ (b : G) * χ (u : G) = χ (k : G) * χ g := by
    rw [← map_mul,← map_mul,D.model.split.factor]
  have hc : (χ (k : G))⁻¹ * χ (b : G) = χ g * (χ (u : G))⁻¹ := by
    have hk : χ (k : G) ≠ 0 := (χ.toHomUnits _).ne_zero
    have hu : χ (u : G) ≠ 0 := (χ.toHomUnits _).ne_zero
    apply mul_right_cancel₀ hu
    rw [mul_assoc,he,inv_mul_cancel_left₀ hk,mul_assoc,inv_mul_cancel₀ hu,mul_one]
  unfold coeff
  rw [D.model.sections.translate,← D.model.split.factor (k*g),D.model.formula,D.positive]
  let y : ℂ := D.model.sections.realize v u
  let d := Real.sqrt (D.model.split.δ b)
  change (χ (k : G))⁻¹ * ((d * ((d : ℂ) * χ (b : G))) * y) =
    (Complex.normSq (d : ℂ) : ℂ) * (χ g * ((χ (u : G))⁻¹ * y))
  rw [Complex.normSq_ofReal,Complex.ofReal_mul]
  calc
    _ = (d : ℂ) * d * ((χ (k : G))⁻¹ * χ (b : G)) * y := by ring
    _ = _ := by rw [hc]; ring

/-- The compact integral intertwines the principal series with the given line. -/
theorem integral_act (g : G) (v : X.V) : D.integral (X.act g v) = χ g * D.integral v := by
  change (∫ k, D.coeff (X.act g v) k ∂D.model.dk) =
    χ g * ∫ k, D.coeff v k ∂D.model.dk
  rw [← integral_const_mul]
  exact D.model.sections.picture.change_integral g (fun k ↦ χ g * D.coeff v k) _
    (continuous_const.mul (D.continuous_coeff v)) (D.integrable _) (D.translate g v)

end Data

end BMSZ.Theory.GLPrincipal

import CombUnipotent.Analysis.PrincipalWittBundle

/-! # Unimodularity and normalized compact integration on the source -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt.Three
open MeasureTheory MeasureTheory.Measure Real BMSZ.Analysis.Positive

def weyl : G :=
  ⟨(datum.J.toContinuousLinearMap,-datum.J.toContinuousLinearMap),by
    constructor
    · intro x
      change -datum.J (datum.J x) = x
      rw [datum.sq,neg_neg]
    · intro x
      change datum.J (-datum.J x) = x
      rw [map_neg,datum.sq,neg_neg]
    · intro x y
      exact datum.iso x (datum.J y)
    · intro q x
      exact hermitian.R_J _ _⟩

theorem commute (t : ℝ) : weyl * axis t = axis (-t) * weyl := by
  apply datum.ext
  intro x
  rw [datum.mul_apply,datum.mul_apply,axis_apply,axis_apply]
  change complex (diagonal t x) = diagonal (-t) (complex x)
  simp [complex,diagonal]

theorem modulus_a (t : ℝ) :
    modularCharacter (axis t) = 1 := by
  have h : modularCharacter (axis t) = modularCharacter (axis (-t)) := by
    have e := congrArg modularCharacter (commute t)
    rw [map_mul,map_mul,mul_comm] at e
    exact mul_right_cancel₀ (modularCharacterFun_pos weyl).ne' e
  have he : modularCharacter (axis t) * modularCharacter (axis t) = 1 := by
    conv_lhs => rhs; rw [h]
    rw [← map_mul,← axis_inverse,mul_inv_cancel,map_one]
  have hp : 0 ≤ modularCharacter (axis t) := bot_le
  change modularCharacter (axis t) = 1
  exact (sq_eq_sq₀ hp zero_le_one).mp (by rw [sq,he,one_pow])

variable (dg : Measure (G)) [dg.IsHaarMeasure]

include dg in
theorem modulus_K (k : K) : modularCharacter (k : G) = 1 := by
  let f (x : K) := (modularCharacter (x : G) : ℝ)
  have hc : Continuous f := (ANCoordinates.modular_continuous dg).comp continuous_subtypeVal
  obtain ⟨m,_,hm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have h (u : K) : f u ≤ 1 := by
    have hu : f (m*u) ≤ f m := hm (Set.mem_univ _)
    have he : f (m*u) = f m * f u := by simp only [f,Subgroup.coe_mul,map_mul,NNReal.coe_mul]
    have hp : 0 < f m := modularCharacterFun_pos _
    rw [he] at hu
    exact le_of_mul_le_mul_left (by simpa using hu) hp
  have he : f k * f k⁻¹ = 1 := by
    simp only [f,← NNReal.coe_mul,← map_mul,← Subgroup.coe_mul,mul_inv_cancel,
      Subgroup.coe_one,map_one,NNReal.coe_one]
  have h' : f k = 1 :=
    le_antisymm (h k) (he ▸ mul_le_of_le_one_right (by unfold f; positivity) (h k⁻¹))
  exact NNReal.coe_injective h'

include dg in
theorem modulus (g : G) : modularCharacter g = 1 := by
  obtain ⟨r,k,l,_,h⟩ := kak g
  conv_lhs => rw [h]
  rw [map_mul,map_mul,modulus_K dg k,modulus_K dg l,modulus_a,one_mul,mul_one]

instance right_invariant : dg.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    rw [isMulLeftInvariant_eq_smul (dg.map (· * g)) dg,
      ← modularCharacterFun_eq_haarScalarFactor dg]
    change modularCharacter g • dg = dg
    rw [modulus dg,one_smul]

end BMSZ.Analysis.Principal.Model.Witt.Three

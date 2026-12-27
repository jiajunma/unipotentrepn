import CombUnipotent.Analysis.PrincipalWittUpper

/-!
# An explicit Weyl element and unimodularity of the two matrix groups
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QMat
open MeasureTheory MeasureTheory.Measure Real Witt Plane Polar BMSZ.Analysis.Positive

variable (s : Form)

theorem weyl_unitary : prod s.axis.J (starM s.axis.J) = unit := by
  simp [Axis.J,starM,prod,adj_zero,adj_e,adj_smul,e_mul,mul_e,zero_mul,mul_zero,
    mul_smul_left,smul_smul,s.sign_sq,unit]

theorem unitary_weyl : prod (starM s.axis.J) s.axis.J = unit := by
  rw [s.axis.off]
  simp [Axis.J,starM,adj_zero,adj_e,adj_smul,smul_smul,s.sign_sq,unit]

def weyl : Iso s :=
  ⟨s.axis.J,by
    constructor
    · rw [prod_assoc,weyl_unitary,prod_unit]
    · rw [unitary_weyl,unit_prod]⟩

theorem commute (r : ℝ) :
    weyl s * (matrices s).plane.a r = (matrices s).plane.a (-r) * weyl s := by
  apply Subtype.ext
  change prod s.axis.J (s.axis.upper r 0) = prod (s.axis.upper (-r) 0) s.axis.J
  rw [s.axis.off]
  simp [prod,Axis.J,Axis.upper,zero_mul,mul_zero,e_mul,mul_smul_left]

theorem moves_light :
    ((matrices s).plane.act (weyl s) light).2.1 ≠ 0 := by
  change (s.axis.extract (congruence s.axis.J (s.axis.embed light))).2.1 ≠ 0
  have h : s.axis.sign ≠ 0 := by intro e; have he := s.sign_sq; simp [e] at he
  simp [Axis.extract,congruence,Axis.embed,light,herm,prod,starM,Axis.J,
    adj_smul,adj_zero,adj_e,mul_smul_left,mul_smul_right,e_mul,mul_zero,zero_mul,
    mul_e,h,center]

theorem kak (g : Iso s) :
    ∃ k l : K s, g = k * (matrices s).plane.a ((matrices s).plane.radial g) * l :=
  (matrices s).plane.kak_of_move (w := ⟨weyl s,weyl_unitary s⟩) (moves_light s) g

theorem modulus_a (t : ℝ) :
    modularCharacter ((matrices s).plane.a t) = 1 := by
  let D := (matrices s).plane
  have h : modularCharacter (D.a t) = modularCharacter (D.a (-t)) := by
    have e := congrArg modularCharacter (commute s t)
    rw [map_mul,map_mul,mul_comm] at e
    exact mul_right_cancel₀ (modularCharacterFun_pos (weyl s)).ne' e
  have he : modularCharacter (D.a t) * modularCharacter (D.a t) = 1 := by
    conv_lhs => rhs; rw [h]
    rw [← map_mul,D.a_mul,add_neg_cancel,D.a_zero,map_one]
  have hp : 0 ≤ modularCharacter (D.a t) := bot_le
  change modularCharacter (D.a t) = 1
  exact (sq_eq_sq₀ hp zero_le_one).mp (by rw [sq,he,one_pow])

variable (dg : Measure (Iso s)) [dg.IsHaarMeasure]

include dg in
theorem modulus_K (k : K s) : modularCharacter (k : Iso s) = 1 := by
  let f (x : K s) := (modularCharacter (x : Iso s) : ℝ)
  have hc : Continuous f := (ANCoordinates.modular_continuous dg).comp continuous_subtypeVal
  obtain ⟨m,_,hm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have h (u : K s) : f u ≤ 1 := by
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
theorem modulus (g : Iso s) : modularCharacter g = 1 := by
  obtain ⟨k,l,h⟩ := kak s g
  conv_lhs => rw [h]
  rw [map_mul,map_mul,modulus_K s dg k,modulus_K s dg l,modulus_a,one_mul,mul_one]

instance right : dg.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    rw [isMulLeftInvariant_eq_smul (dg.map (· * g)) dg,
      ← modularCharacterFun_eq_haarScalarFactor dg]
    change modularCharacter g • dg = dg
    rw [modulus s dg,one_smul]

end BMSZ.Analysis.Principal.Model.QMat

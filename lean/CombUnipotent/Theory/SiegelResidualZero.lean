import CombUnipotent.Theory.SiegelResidualTypes

/-! # Compact orthogonality in the reciprocal scalar sections -/

noncomputable section

namespace BMSZ.Theory.SiegelResidual
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open SiegelFrobenius MeasureTheory

attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
open Diagonal.Forms StarExact.IntegralTests
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} (P : F.SiegelFactors) (Z : F.Residue (Lower xs))
variable {L : Sections R} (B : Dual P L) (r : Lower xs)

theorem orthogonal (h : Simple Z) (e : Image P Z B r) (χ : R.native.K →* ℂ)
    (ht : Continuous χ) (hn : ¬ Includes L e.map.range χ)
    (x : (factor P).X) (c : ℂ) (hx : ∀ a, (chart P).compact x a = (χ a)⁻¹ * c)
    (w : Z.space r) : integral P Z B r e w x = 0 := by
  let : UniformSpace (Z.space r) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (Z.space r) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (Z.space r) := QuotientAddGroup.completeSpace_right _
    (relations (Symplectic.source (Z.d r).ambient)).toAddSubgroup
  let T := fun a : R.native.K ↦ (χ a)⁻¹ • row Z r a.val
  have hc (v) : Continuous fun a ↦ T a v :=
    (ht.inv₀ (SiegelFourier.nonzero _)).smul ((strong_row Z r v).comp continuous_subtypeVal)
  have hm (a b v) : T a (T b v) = T (a*b) v := by
    apply e.injective h
    change e.map ((χ a)⁻¹ • row Z r a.val ((χ b)⁻¹ • row Z r b.val v)) =
        e.map ((χ (a*b))⁻¹ • row Z r (a*b).val v)
    rw [map_smul,e.equivariant,map_smul,e.equivariant,map_smul,map_smul,e.equivariant,
      Subgroup.coe_mul,map_mul,mul_inv_rev,smul_smul,mul_comm,map_mul]
    rfl
  obtain ⟨y,hy,hr⟩ := SiegelRankOne.fixed_mean (R := R) T hc hm w
  have hz : e.map y = 0 := by
    by_contra hu
    apply hn
    refine ⟨e.map y,⟨_,rfl⟩,hu,fun a ↦ ?_⟩
    have ha := congrArg (fun z ↦ χ a • z) (hy a)
    change χ a • ((χ a)⁻¹ • row Z r a.val y) = _ at ha
    rw [smul_inv_smul₀ (SiegelFourier.nonzero _ _)] at ha
    rw [← e.equivariant,ha,map_smul]
  let φ := (ContinuousMap.evalCLM ℂ (M := ℂ) 1).comp (B.compact.comp e.map)
  have he := (hr φ).2
  rw [integral_apply]
  have he' (a) : (chart P).compact x a * B.compact (e.map w) a = c * φ (T a w) := by
    rw [hx]
    change _ = c * B.compact (e.map ((χ a)⁻¹ • row Z r a.val w)) 1
    rw [map_smul,e.equivariant,map_smul,smul_apply,smul_eq_mul,← B.translate,Subgroup.subtype_apply]
    ring
  simp_rw [he']
  rw [integral_const_mul,← he]
  change c * B.compact (e.map y) 1 = 0
  rw [hz,map_zero]
  exact mul_zero _

end BMSZ.Theory.SiegelResidual

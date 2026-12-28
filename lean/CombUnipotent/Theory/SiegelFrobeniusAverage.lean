import CombUnipotent.Theory.SiegelFrobeniusTypes

/-! # Compact projections on each actual full lift -/

noncomputable section

namespace BMSZ.Theory.SiegelFrobenius
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact

attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} (P : F.SiegelFactors) (i : Cases s xs)
open StarExact.IntegralTests
open MeasureTheory

theorem mul (a b : R.G) (x : Space P) : act P a (act P b x) = act P (a*b) x := by
  funext j
  change ((P.series j).τ a * (P.series j).τ b) (x j) = (P.series j).τ (a*b) (x j)
  rw [map_mul]

theorem unit (x : Space P) : act P 1 x = x := by
  funext j
  change (P.series j).τ 1 (x j) = _
  rw [map_one]
  rfl

theorem projected {j : Cases s xs} (e : Copy P j) (x : F.space j) :
    ∃ y : F.space j,
      (∀ a : R.native.K, F.action j a.val y = weight F i a • y) ∧
      ∀ φ : F.space j →L[ℂ] ℂ, φ y =
        ∫ a : R.native.K, (weight F i a)⁻¹ * φ (F.action j a.val x) ∂R.dk := by
  let : UniformSpace (F.space j) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (F.space j) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (F.space j) := QuotientAddGroup.completeSpace_right _
    (relations (Symplectic.source (F.d j).ambient)).toAddSubgroup
  let T := fun a : R.native.K ↦ (weight F i a)⁻¹ • F.action j a.val
  have ht (w) : Continuous fun a ↦ T a w :=
    ((regular F i).inv₀ (SiegelFourier.nonzero _)).smul
      ((continuous_action F j w).comp continuous_subtypeVal)
  have hm (a b w) : T a (T b w) = T (a*b) w := by
    apply e.injective
    change e.map ((weight F i a)⁻¹ • F.action j a.val
      ((weight F i b)⁻¹ • F.action j b.val w)) =
        e.map ((weight F i (a*b))⁻¹ • F.action j (a*b).val w)
    rw [map_smul,e.equivariant,map_smul,e.equivariant,map_smul,map_smul,e.equivariant,mul,
      Subgroup.coe_mul,map_mul,mul_inv_rev,smul_smul,mul_comm]
  obtain ⟨y,hy,hr⟩ := SiegelRankOne.fixed_mean (R := R) T ht hm x
  refine ⟨y,fun a ↦ ?_,fun φ ↦ ?_⟩
  · have h := congrArg (fun z ↦ weight F i a • z) (hy a)
    change weight F i a • ((weight F i a)⁻¹ • F.action j a.val y) = _ at h
    rwa [smul_inv_smul₀ (SiegelFourier.nonzero _ _)] at h
  · refine (hr φ).2.trans ?_
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun _ ↦ map_smul φ _ _

end BMSZ.Theory.SiegelFrobenius

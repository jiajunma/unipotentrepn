import CombUnipotent.Howe.OppositeCover
import CombUnipotent.Howe.SheetDensity
import CombUnipotent.Analysis.IntegralCycleReflectionCover
import CombUnipotent.Analysis.IntegralCycleReflectionVacuum
import CombUnipotent.Analysis.IntegralMarkCharacterNative

/-!
# The two vacuum squares in the opposite chart

When d is negative the two grade determinants are reciprocal.
Prove the identity first on the real compact subgroup and use
polynomial density on every component. For positive d the relevant
exponent vanishes since the opposite member has equal signatures.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen.Moment
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}

open Analysis.Symplectic Cycle

theorem opposite_grade (Q : ClassicalSpace V) (g : V ≃ₗ[ℂ] V) :
    gradeDet Q.opposite g 1 = gradeDet Q g (-1) := by
  have e : Q.opposite.S.eigenspace 1 = Q.S.eigenspace (-1) := by
    ext x
    rw [Module.End.mem_eigenspace_iff,Module.End.mem_eigenspace_iff,Q.opposite_S,
      neg_smul,neg_eq_iff_eq_neg]
  rw [gradeDet,gradeDet,e]

theorem reciprocal_grades (hd : Q.d = -1) {g : V ≃ₗ[ℂ] V} (hg : g ∈ Q.complexK) :
    gradeDet Q g 1 * gradeDet Q g (-1) = 1 := by
  obtain ⟨p,hp⟩ := grade_polynomial Q 1
  obtain ⟨q,hq⟩ := grade_polynomial Q (-1)
  have h (k) (hk : k ∈ Q.compactGroup) : ev k.toLinearMap (p*q-1) = 0 := by
    have hk' : k ∈ Q.complexK := ⟨hk.1.1,hk.2⟩
    let r : Q.realGroup := ⟨k,hk.1⟩
    have hm : gradeDet Q k (-1) = LinearMap.det (OrthogonalSum.negative Q r) := by
      simpa only [Characters.factor,pow_zero,pow_one,one_mul] using Characters.factor_grade r hk
    have he : gradeDet Q k 1 = LinearMap.det (OrthogonalSum.positive Q r) :=
      (Stabilizer.SquareRoot.positive_det Q r hk).symm
    rw [map_sub,map_mul,map_one,hp k hk',hq k hk',hm,he,
      OrthogonalSum.complementary_det Q hd r hk,sub_self]
  have e := Q.compact_poly _ h _ hg
  rwa [map_sub,map_mul,map_one,hp g hg,hq g hg,sub_eq_zero] at e

theorem exchange_vacuum (d : P.IsHoweDual Q)
    (h : Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature) :
    Stabilizer.VacuumSquares t (oppositeCover s) P.gradingSignature Q.opposite.gradingSignature := by
  constructor
  · intro k
    rw [h.2,Q.gradingSignature_swap Q.opposite Q.opposite_S]
    rfl
  intro g
  change s.vacuum g ^ 2 = gradeDet Q.opposite (s.rep g) 1 ^ _
  rw [h.1,opposite_grade]
  rcases Q.d_cases with hd|hd
  · have he := P.gradingSignature_eq_of_d_neg (show P.d = -1 by rw [d.symm.d_eq,hd])
    simp [he]
  have e := reciprocal_grades hd (s.compact g)
  rw [eq_inv_of_mul_eq_one_left e,inv_zpow,← zpow_neg,neg_sub]

end BMSZ.AC

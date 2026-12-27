import CombUnipotent.Theory.MixedParameterScalarBasis

/-! # The real and quaternionic matrix coordinates and their sizes -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Scalar
open Module ClassicalSpace Matrix

variable {K V U ι : Type} [DivisionRing K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U] [Fintype ι] [DecidableEq ι]
  {J : V →ₗ⋆[ℂ] V} {A : U →ₗ⋆[ℂ] U} (d : Scalar K A)
  (e : V ≃ₗ[ℂ] (ι → U)) (h : Intertwines J (space ι A) e.toLinearMap)

def toGL : centralizing J ≃* GL ι K := (transfer e h).trans d.group.symm

theorem toGL_apply (g : centralizing J) (x : V) (i : ι) :
    e (g.val x) i = ∑ j, d.act ((d.toGL e h g).val i j) (e x j) := by
  have t : d.action (d.toGL e h g) = transfer e h g :=
    d.group.apply_symm_apply (transfer e h g)
  rw [← d.action_apply,t]
  change _ = e (g.val (e.symm (e x))) i
  rw [e.symm_apply_apply]

end Scalar


namespace Scalar
open Module ClassicalSpace Matrix
open GoodUnitary (Slots)
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {J : V →ₗ⋆[ℂ] V} {b : DualPart}


theorem real_basis (h : JSquare false J) (hd : finrank ℂ V = b.sum) :
    ∃ e : V ≃ₗ[ℂ] (Slots b → ℂ), Intertwines J (space _ realJ) e.toLinearMap :=
  h.equiv (square real_square) (by rw [finrank_pi,GoodUnitary.rank,hd])

theorem quaternion_basis (h : JSquare true J) (hd : finrank ℂ V = b.sum)
    (he : b.sum % 2 = 0) :
    ∃ e : V ≃ₗ[ℂ] (Slots (GLUnitary.quaternionBlocks b) → ℂ × ℂ),
      Intertwines J (space _ quaternionJ) e.toLinearMap := by
  apply h.equiv (square quaternion_square)
  rw [hd,finrank_pi_fintype]
  simp only [finrank_prod,finrank_self,Finset.sum_const,Finset.card_univ,GLUnitary.quaternion_rank,
    smul_eq_mul]
  omega

def realMatrix (h : JSquare false J) (hd : finrank ℂ V = b.sum) :
    centralizing J ≃* GL (Slots b) ℝ :=
  real.toGL (real_basis h hd).choose (real_basis h hd).choose_spec

def quaternionMatrix (h : JSquare true J) (hd : finrank ℂ V = b.sum)
    (he : b.sum % 2 = 0) :
    centralizing J ≃* GL (Slots (GLUnitary.quaternionBlocks b)) (Quaternion ℝ) :=
  quaternion.toGL (quaternion_basis h hd he).choose (quaternion_basis h hd he).choose_spec

end Scalar

end BMSZ.Theory.MixedParameter

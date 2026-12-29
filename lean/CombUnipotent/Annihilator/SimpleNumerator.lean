import CombUnipotent.Annihilator.WeightMoment
import CombUnipotent.Annihilator.Numerator

/-! # The Joseph expression as the numerator of an actual simple module -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

namespace Standards
variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
  [A : BMSZ.LocalAssumptions.RootAndCentre R]
  [C : BMSZ.LocalAssumptions.FiniteCharacters T]
  [H : BMSZ.LocalAssumptions.HighestCharacters Z]
  [N : BMSZ.LocalAssumptions.VermaNumbers Z]


section
variable [Fintype R.weyl]

theorem simple_expansion (u : R.weyl) (q : Q.Q) (hr : R.RegularWeight (lam+q.val))
    (hd : R.DominantWeight (lam+q.val)) :
    Z.simple (u.val (lam+q.val)) =
      ∑ v, (Z.jantzen P c lam u v : ℂ) • Z.verma (v.val (lam+q.val)) := by
  let ev : Coh (P.system c.χ lam) →ₗ[ℂ] KGroup I :=
    (chart (P.invariant c lam A.centre.2 T.invariantCharacters)).value q
  rw [← Z.eq_3_5 P c lam u q hr hd]
  change ev (Z.irreducible P c lam u) = _
  rw [Z.expansion P c lam u,map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [map_smul]
  exact congrArg ((Z.jantzen P c lam u v : ℂ) • ·) ((Z.basis P c lam).value v q)

/-- This finite numerator is formed before any choice of degree or orbit. -/
def coefficients (u : R.weyl) (ν : B.Weight) : KGroup B.Weight :=
  ∑ v, (Z.jantzen P c lam u v : ℂ) • irrBasis B.Weight (v.val ν)

theorem denominator_simple [L : BMSZ.LocalAssumptions.OrdinaryBasis R]
    (u : R.weyl) (q : Q.Q) (hr : R.RegularWeight (lam+q.val)) (hd : R.DominantWeight (lam+q.val)) :
    R.denominator (R.profile (Y.obj (Z.label (u.val (lam+q.val))))) =
      ⇑(Z.coefficients P c lam u (lam+q.val)) := by
  rw [← R.character_simple,← simple,Z.simple_expansion P c lam u q hr hd,
    map_sum,map_sum,coefficients]
  funext μ
  rw [Finset.sum_apply,sum_apply]
  exact Finset.sum_congr rfl fun v _ ↦ by
    rw [map_smul,map_smul,Pi.smul_apply,Z.verma_difference (R.positive_of_geometry R.root_geometry),
      Finsupp.smul_apply,B.delta]

theorem terms (u : R.weyl) (ν : B.Weight) (d : ℕ) :
    B.evaluatePowers d (Z.coefficients P c lam u ν) = Z.numerator P c lam u d ν := by
  rw [coefficients,map_sum,numerator,Z.expansion P c lam u,map_sum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [map_smul,map_smul,LinearMap.smul_apply,B.evaluate_delta,Z.matrix_verma,R.on_power]

end

/-- Character interpretation of (3.10) at every regular dominant specialization. -/
theorem moment_simple [L : BMSZ.LocalAssumptions.OrdinaryBasis R]
    (u : R.weyl) (q : Q.Q) (hr : R.RegularWeight (lam+q.val))
    (hd : R.DominantWeight (lam+q.val)) (d : ℕ) :
    B.moment (R.denominator (R.profile (Y.obj (Z.label (u.val (lam+q.val)))))) d =
      Z.numerator P c lam u d (lam+q.val) := by
  have := R.root_geometry.finite
  let : Fintype R.weyl := Fintype.ofFinite _
  rw [Z.denominator_simple P c lam u q hr hd,B.moment_fin,Z.terms]

end Standards
end BMSZ.Counting.Continuation.AV

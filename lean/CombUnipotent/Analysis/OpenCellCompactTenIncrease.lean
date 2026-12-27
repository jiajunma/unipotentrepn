import CombUnipotent.Analysis.OpenCellCompactTenScalar

/-! # Increasing the fixed subspace by a character-trivial multiplier -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped ComplexConjugate
namespace Siegel
namespace Quaternionic
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {U I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {D : Datum I U} (E : D.Paper V) (hJ : E.s = -1)
  {P : Type*} [Group P] [TopologicalSpace P] (S : D.Parabolic P)
  {M : Type*} [CommMonoid M] (ψ : P →* M)

def fixed (A : D.levi) := LinearMap.eqLocus (E.complexBlock A) LinearMap.id

theorem comp (A B : D.levi) (v : V) :
    E.complexBlock (D.left A B) v = E.complexBlock A (E.complexBlock B v) := by
  simp only [E.block_apply,E.e.apply_symm_apply]
  rfl

theorem eye (v : V) : E.complexBlock D.eye v = v := E.e.symm_apply_apply v

theorem inv_cancel (p : P) (v : V) :
    E.complexBlock (S.A p⁻¹) (E.complexBlock (S.A p) v) = v := by
  rw [← comp,← S.A_mul,inv_mul_cancel,S.A_one,eye]

include hJ in
theorem increase (r : P) {x : V} (hx : E.complexBlock (S.A r) x ≠ x) :
    ∃ t : P, S.scalar ψ (S.A t) ∧ fixed E (S.A r) < fixed E (S.A (t⁻¹*r)) := by
  let A := S.A r
  have hp (v) (hv : v ∈ fixed E A) : E.J v ∈ fixed E A := by
    change E.complexBlock A (E.J v) = E.J v
    rw [E.commute_real,show E.complexBlock A v = v from hv]
  have hy : E.complexBlock A x ∉ fixed E A := by
    intro h
    change E.complexBlock (S.A r) (E.complexBlock (S.A r) x) = E.complexBlock (S.A r) x at h
    have he := congrArg (E.complexBlock (S.A r⁻¹)) h
    rw [inv_cancel,inv_cancel] at he
    exact hx he
  obtain ⟨B,hB,hu,he,hf⟩ := scalar E hJ S ψ (x := x) hx hy hp
  obtain ⟨t,rfl⟩ := S.A_onto _ hu
  refine ⟨t,hB,?_,?_⟩
  · intro v hv
    change E.complexBlock (S.A (t⁻¹*r)) v = v
    rw [S.A_mul,comp,show E.complexBlock (S.A r) v = v from hv]
    exact (congrArg (E.complexBlock (S.A t⁻¹)) (hf v hv).symm).trans (inv_cancel E S t v)
  · intro hl
    apply hx
    apply hl
    change E.complexBlock (S.A (t⁻¹*r)) x = x
    rw [S.A_mul,comp,← show E.complexBlock (S.A t) x = E.complexBlock (S.A r) x from he,
      inv_cancel]

end Quaternionic
end Siegel
end Compact
end BMSZ.Analysis.OpenCell

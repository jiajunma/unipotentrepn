import CombUnipotent.Theory.GoodSobolevStrong

/-! # Strong derivatives of the unitary orbit on the Hilbert completion -/

noncomputable section

namespace BMSZ.Theory.GoodSobolev
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Analysis.OpenCell Analysis.OpenCell.Closure Analysis.OpenCell.Compact
open Filter Topology
open scoped InnerProductSpace

variable {E H : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (j : E →L[ℂ] H)
  {p : ℝ → E →L[ℂ] E} {U : ℝ → H → H} {D : E →L[ℂ] E}
  (add : ∀ s t x, p (s+t) x = p s (p t x))
  (adj : ∀ t x y, ⟪j x,U t y⟫_ℂ = ⟪j (p (-t) x),y⟫_ℂ)
  (hd : ∀ x (L : E →L[ℂ] ℂ), HasDerivAt (fun s ↦ L (p s x)) (L (D x)) 0)
  {y z : H} (hv : ∀ x, ⟪j x,z⟫_ℂ = -⟪j (D x),y⟫_ℂ)

include add adj hd hv

theorem coefficient (x : E) (t : ℝ) :
    HasDerivAt (fun s ↦ ⟪j x,U s y⟫_ℂ) ⟪j x,U t z⟫_ℂ t := by
  let w := p (-t) x
  have hh : HasDerivAt (fun r ↦ ⟪y,j (p r w)⟫_ℂ) ⟪y,j (D w)⟫_ℂ (t-t) := by
    rw [sub_self]
    exact hd w ((innerSL ℂ y).comp j)
  have hh' := hh.scomp (h := fun s ↦ t-s) t ((hasDerivAt_id' t).const_sub t)
  have he := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hh'
  rw [adj,hv]
  simp only [neg_one_smul,map_neg,ContinuousLinearEquiv.coe_coe,Complex.conjCLE_apply,
    inner_conj_symm] at he
  apply he.congr_of_eventuallyEq
  refine Eventually.of_forall fun s ↦ ?_
  change ⟪j x,U s y⟫_ℂ = Complex.conjCLE ⟪y,j (p (t-s) (p (-t) x))⟫_ℂ
  rw [adj,Complex.conjCLE_apply,inner_conj_symm,← add,show t-s + -t = -s by ring]

theorem orbit [CompleteSpace H] (hj : DenseRange j) (hc : ∀ v, Continuous fun t ↦ U t v) (t : ℝ) :
    HasDerivAt (fun s ↦ U s y) (U t z) t :=
  strong hj (hc z) (coefficient j add adj hd hv) t

end BMSZ.Theory.GoodSobolev

import CombUnipotent.Analysis.OpenCellCompactTenCurve

/-! # An elementary family meeting a prescribed vector -/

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
  (f : V →ₗ[ℂ] ℂ)

theorem choose (x y : V) (h : f x ≠ 0) :
    ∃ d e : V, ∀ z : ℂ,
      E.complexBlock (curve E hJ f d e z) x = x + z • (y - x) := by
  have hh := solve E.J (neg E hJ) (b := conj (f (E.J x))) (Or.inl h)
  obtain ⟨d,hd⟩ := hh (y-x)
  obtain ⟨e,he⟩ := hh (Complex.I • (y-x))
  refine ⟨d,e,fun z ↦ ?_⟩
  have h' (r : ℝ) (w : V) : E.J (r • w) = r • E.J w := by
    rw [← Complex.coe_smul,map_smulₛₗ,Complex.conj_ofReal,Complex.coe_smul]
  rw [curve_apply]
  change x + (f x • (z.re • d + z.im • e) -
    conj (f (E.J x)) • E.J (z.re • d + z.im • e)) = _
  rw [map_add,h',h',smul_add,smul_add,add_sub_add_comm,
    smul_comm (f x),smul_comm (f x) z.im,smul_comm (conj _),smul_comm (conj _) z.im,
    ← smul_sub,← smul_sub,hd,he,← Complex.coe_smul,← Complex.coe_smul,
    ← mul_smul,← add_smul,Complex.re_add_im]

def params (x y : V) := {z : ℂ | f (x + z • (y-x)) ≠ 0}

theorem connected (x y : V) (h : f x ≠ 0) : PreconnectedSpace (params f x y) := by
  have hs : (params f x y)ᶜ ⊆ {-f x/f (y-x)} := by
    intro z hz
    change ¬ f (x + z • (y-x)) ≠ 0 at hz
    rw [not_not,map_add,map_smul,smul_eq_mul] at hz
    apply Set.mem_singleton_iff.mpr
    by_cases hn : f (y-x) = 0
    · simp [hn,h] at hz
    · exact (eq_div_iff hn).mpr (eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hz))
  have hx := Set.Countable.isConnected_compl_of_one_lt_rank
    (show 1 < Module.rank ℝ ℂ by rw [Complex.rank_real_complex]; norm_num)
    ((Set.countable_singleton _).mono hs)
  rw [compl_compl] at hx
  exact isPreconnected_iff_preconnectedSpace.mp hx.isPreconnected

end Quaternionic
end Siegel
end Compact
end BMSZ.Analysis.OpenCell

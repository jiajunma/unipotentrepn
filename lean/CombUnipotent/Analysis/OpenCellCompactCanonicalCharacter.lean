import CombUnipotent.Analysis.OpenCellCompactCanonicalFlag

/-! # Extending a parabolic character modulus from a compact decomposition -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
namespace Iwasawa
variable {J K : Type*} [Group J] [Group K]
  [TopologicalSpace J] [IsTopologicalGroup J] [TopologicalSpace K] [CompactSpace K]
  {P : Subgroup J} {i : K →* J}
variable (hP : IsClosed (P : Set J)) (hi : Continuous i)
    (h : ∀ x : J, ∃ t : P, ∃ k, x = t * i k)
    {c : P →* ℂ} (hc : Continuous c)

include hP hi hc in
omit [IsTopologicalGroup J] in
theorem norm_unique {x y : P × K} (e : factor P i x = factor P i y) :
    ‖c x.1‖₊ = ‖c y.1‖₊ := by
  have he : i (y.2*x.2⁻¹) = ((y.1⁻¹ * x.1 : P) : J) := by
    change (x.1 : J)*i x.2 = (y.1 : J)*i y.2 at e
    rw [map_mul,map_inv]
    change _ = (y.1 : J)⁻¹ * x.1
    rw [← mul_inv_cancel_right (x.1 : J) (i x.2),e,mul_assoc,inv_mul_cancel_left]
  have hm : y.2*x.2⁻¹ ∈ P.comap i := by
    change i _ ∈ P
    rw [he]
    exact Subtype.prop _
  have hh := Extension.on_compact hP hi hc ⟨_,hm⟩
  change ‖c ⟨i (y.2*x.2⁻¹),hm⟩‖ = 1 at hh
  rw [show (⟨i (y.2*x.2⁻¹),hm⟩ : P) = y.1⁻¹*x.1 from Subtype.ext he] at hh
  apply NNReal.eq
  change ‖c x.1‖ = ‖c y.1‖
  rw [← mul_one ‖c y.1‖,← hh,← norm_mul,← map_mul,mul_inv_cancel_left]

include hP hi h hc in
theorem canonical :
    ∃ δ : J → ℝ≥0, Flag P (project P) i δ ∧ ∀ t : P, δ t = ‖c t‖₊ := by
  have hq := (factor_closed hP hi).isQuotientMap (factor_continuous P hi) (factor_onto h)
  obtain ⟨s,hs⟩ := (factor_onto h).hasRightInverse
  let δ (x : J) := ‖c (s x).1‖₊
  have he (t : P) (k : K) : δ (t*i k) = ‖c t‖₊ :=
    norm_unique (x := s (t*i k)) (y := (t,k)) hP hi hc (hs _)
  have hp (t : P) : δ t = ‖c t‖₊ := by simpa only [map_one,mul_one] using he t 1
  refine ⟨δ,⟨QuotientGroup.continuous_mk.comp continuous_inv,project_eq,hi,project_onto h,
    ?_,?_,?_,?_⟩,hp⟩
  · rw [hq.continuous_iff]
    have he' : δ ∘ factor P i = fun x : P × K ↦ ‖c x.1‖₊ := funext fun x ↦ he x.1 x.2
    rw [he']
    exact (hc.comp continuous_fst).nnNorm
  · intro x
    exact nnNorm_pos.mpr (left_ne_zero_of_mul_eq_one (by
      rw [← map_mul,mul_inv_cancel,map_one] : c (s x).1 * c (s x).1⁻¹ = 1))
  · intro k
    simpa using he 1 k
  · intro a ha x
    obtain ⟨t,k,rfl⟩ := h x
    have he' := he (⟨a,ha⟩*t) k
    rw [map_mul,nnNorm_mul,Subgroup.coe_mul,mul_assoc] at he'
    rw [he',he]
    exact congrArg (· * _) (hp ⟨a,ha⟩).symm

end Iwasawa
end Compact
end BMSZ.Analysis.OpenCell

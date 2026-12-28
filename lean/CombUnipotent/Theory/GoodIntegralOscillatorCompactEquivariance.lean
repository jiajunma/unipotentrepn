import CombUnipotent.Theory.GoodIntegralOscillatorCompactProjection
import CombUnipotent.Theory.GoodIntegralOscillatorCompactCutoff

/-! # A stable subspace contains any highest line it detects -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer
variable {ι : Type} [Fintype ι]
open Module
namespace Proj
variable {S : Submodule ℂ (Poly ι)} {p q : Poly ι}

theorem Matches.eigen (h : Matches S q p) (hq : q ∈ S)
    {A : ι → ι → ℂ} {c : ℂ} (ha : field A q ∈ S)
    (hb : ∀ u ∈ S, field (opposite A) u ∈ S)
    (he : field A p = c • p) : field A q = c • q := by
  apply sub_eq_zero.mp
  apply determine (S.sub_mem ha (S.smul_mem c hq))
  intro u hu
  have hx : pairing (field A q - c • q) u =
      pairing (field A q) u - pairing (c • q) u := by
    rw [eq_sub_iff_add_eq,← add_left,sub_add_cancel]
  rw [hx,field_transpose,h _ (hb _ hu),← field_transpose,he,smul_left,smul_left,
    h _ hu,sub_self,zero_left]

open Skew

def Stable (U : Submodule ℂ (Entries ι)) :=
  ∀ r t : ι, ∀ f ∈ U, field (row r t) f ∈ U

theorem stable_match {U : Submodule ℂ (Entries ι)} (h : Stable U) (f v : Entries ι)
    (hv : v ∈ U) : ∃ T ≤ U, ∃ g ∈ T, Matches T g f ∧ v ∈ T ∧ Stable T := by
  let W := restrictTotalDegree (ι × ι) ℂ v.totalDegree
  let T := U ⊓ W
  have ht : FiniteDimensional ℂ T :=
    Submodule.finiteDimensional_of_le (show T ≤ W from inf_le_right)
  obtain ⟨g,hg,hm⟩ := exists_match T f
  exact ⟨T,inf_le_left,g,hg,hm,⟨hv,(mem_restrictTotalDegree _ _ _).mpr le_rfl⟩,
    fun r t _ hw ↦ ⟨h r t _ hw.1,cutoff _ hw.2⟩⟩

end Proj
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral

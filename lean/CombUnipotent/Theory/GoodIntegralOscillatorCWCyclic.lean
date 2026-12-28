import CombUnipotent.Theory.GoodIntegralOscillatorCWRegistered

/-! # Cyclic trace for one finite-rank factor -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
namespace FiniteTrace
open LinearMap
variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup G] [Module ℂ G]

theorem pre (u : F →ₗ[ℂ] E) (v : G →ₗ[ℂ] F) [FiniteDimensional ℂ u.range] :
    FiniteDimensional ℂ (u.comp v).range :=
  Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)

theorem cyclic (u : F →ₗ[ℂ] E) (v : E →ₗ[ℂ] F) [FiniteDimensional ℂ u.range] :
    tr (u.comp v) = tr (v.comp u) := by
  let S := u.range.map v
  let p := u.rangeRestrict.comp S.subtype
  let q : u.range →ₗ[ℂ] S := v.restrict fun x hx ↦ ⟨x,hx,rfl⟩
  have h : (v.comp u).range ≤ S := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,⟨x,rfl⟩,rfl⟩
  rw [enlarge _ (LinearMap.range_comp_le_range _ _),enlarge _ h]
  exact trace_comp_comm' q p

theorem split_trace (v : Module.End ℂ F) [FiniteDimensional ℂ v.range]
    (i : E →ₗ[ℂ] F) (q : F →ₗ[ℂ] G) (k : F →ₗ[ℂ] E) (j : G →ₗ[ℂ] F)
    (e : ∀ x, i (k x) + j (q x) = x) :
    tr v = tr (k.comp (v.comp i)) + tr (q.comp (v.comp j)) := by
  have := pre v i
  have := pre v j
  have := pre (v.comp i) k
  have := pre (v.comp j) q
  have he : (v.comp i).comp k + (v.comp j).comp q = v :=
    LinearMap.ext fun x ↦ (map_add v _ _).symm.trans (congrArg v (e x))
  rw [← cyclic (v.comp i) k,← cyclic (v.comp j) q,← add,he]

end FiniteTrace
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral

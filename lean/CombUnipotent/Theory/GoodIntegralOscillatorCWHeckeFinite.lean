import CombUnipotent.Theory.GoodIntegralOscillatorCWHeckeProduct

/-! # Nonzero distinct traces on a finite family are linearly independent -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup
open MeasureTheory hiding average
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
open SiegelResidual

open WavefrontRow.Incidence.Germs.Column
namespace Ordinary

namespace Hecke

variable {ι : Type} [Fintype ι] {π : ι → Theory.Action R.G}
    (q : ∀ i, Admitted R (π i)) (s : ∀ i, (π i).Simple)

omit [Fintype ι] in
theorem finite_list
    (h : ∀ i j, trace (q i) = trace (q j) → i = j)
    (n : ∀ i, trace (q i) ≠ 0) :
    ∃ φ : Option ι × Option ι → tests R,
      (∀ i j, (∀ l, trace (q i) (φ l) = trace (q j) (φ l)) → i = j) ∧
      ∀ i, ∃ l, trace (q i) (φ l) ≠ 0 := by
  let F : Option ι → tests R →ₗ[ℂ] ℂ := fun j ↦ Option.elim j 0 (fun i ↦ trace (q i))
  have w (l : Option ι × Option ι) :
      ∃ f : tests R, F l.1 f = F l.2 f → F l.1 = F l.2 := by
    by_cases he : F l.1 = F l.2
    · exact ⟨0,fun _ ↦ he⟩
    obtain ⟨f,hf⟩ := not_forall.mp (mt LinearMap.ext he)
    exact ⟨f,fun hx ↦ (hf hx).elim⟩
  choose φ hφ using w
  exact ⟨φ,fun i j e ↦ h i j (hφ (some i,some j) (e _)),fun i ↦
    ⟨(some i,none),fun he ↦ n i (hφ (some i,none) he)⟩⟩

include s in
theorem finite_relation
    (h : ∀ i j, trace (q i) = trace (q j) → i = j)
    (n : ∀ i, trace (q i) ≠ 0)
    (z : ι → ℂ) (hz : ∑ i, z i • trace (q i) = 0) :
    ∀ i, z i = 0 := by
  obtain ⟨φ,he,hn⟩ := finite_list q h n
  apply MatrixFamily.relation (family φ q) (fun i ↦ compress_cyclic (q i) φ (s i))
    (family_mul φ q) _ _ z
  · rintro ⟨j,g⟩
    have e := DFunLike.congr_fun hz (right (φ j) g)
    simp only [family,compress_trace]
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
      LinearMap.zero_apply] using e
  · intro i j eq
    apply he i j
    intro l
    simpa only [family,compress_one] using eq (l,1)
  intro i
  obtain ⟨l,hl⟩ := hn i
  exact ⟨(l,1),by simpa only [family,compress_one] using hl⟩

end Hecke
end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral

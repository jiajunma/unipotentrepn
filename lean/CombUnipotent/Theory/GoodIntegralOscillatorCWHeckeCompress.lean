import CombUnipotent.Theory.GoodIntegralOscillatorCWHeckeRight

/-! # Compressing translated tests to a common finite image -/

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

variable {J : Type} (a : Admitted R A) (φ : J → tests R)

/-- The same finite-dimensional space contains the images of every
right translate of the chosen test family. -/
def image : Submodule ℂ A.V := ⨆ j, (evaluation a (φ j)).op.range

instance image_finite [Finite J] : FiniteDimensional ℂ (image a φ) := by
  have : ∀ j, FiniteDimensional ℂ (evaluation a (φ j)).op.range :=
    fun j ↦ (evaluation a (φ j)).finite
  unfold image
  infer_instance

theorem in_image (j : J) (x : A.V) :
    (evaluation a (φ j)).op x ∈ image a φ :=
  le_iSup (fun k ↦ (evaluation a (φ k)).op.range) j ⟨x,rfl⟩

def probe (j : J) : A.V →L[ℂ] image a φ :=
  (evaluation a (φ j)).op.codRestrict (image a φ) (in_image a φ j)

def compress (l : J × R.G) : Module.End ℂ (image a φ) :=
  ((probe a φ l.1).comp (operators A l.2)).toLinearMap.comp (image a φ).subtype

theorem compress_apply (l : J × R.G) (x : image a φ) :
    compress a φ l x = probe a φ l.1 (operators A l.2 x.val) := rfl

theorem compress_trace [Finite J] (j : J) (g : R.G) :
    LinearMap.trace ℂ (image a φ) (compress a φ (j,g)) = trace a (right (φ j) g) := by
  let t := ((evaluation a (φ j)).op.comp (operators A g)).toLinearMap
  have he : t.range ≤ image a φ := by
    rintro _ ⟨x,rfl⟩
    exact in_image a φ j (operators A g x)
  change _ = FiniteTrace.tr (evaluation a (right (φ j) g)).op.toLinearMap
  rw [right_action]
  exact (FiniteTrace.enlarge t he).symm

theorem compress_one [Finite J] (j : J) :
    LinearMap.trace ℂ (image a φ) (compress a φ (j,1)) = trace a (φ j) := by
  rw [compress_trace]
  have he : right (φ j) 1 = φ j := by
    ext x
    change (φ j).val (x * 1⁻¹) = _
    rw [inv_one,mul_one]
  rw [he]

end Hecke
end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral

import CombUnipotent.Analysis.NativeRallisSpherical

/-!
# The star product using the specified reciprocal section

The pairing of the two scalar models is exactly the integral on the
compact group. This identifies the test quotient for arbitrary choices
of models on both sides.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms Analysis.RootDensity
open Analysis.OpenCell.Kernel Analysis.Positive MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {AG UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {Z : Family AG UG RG s xs q} {k : Cases s xs}
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup H] [Module ℂ H]

open Symplectic QuotientDual StarExact StarExact.IntegralTests
variable {u : Z.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections RG} {Y : Sections UG}
namespace SiegelCharacter

variable {π : AG.G →* (E →L[ℂ] E)} {B : Pairing E H}

/-- Keep the scalar pairing and the continuous surjection visible in the
comparison. The target has its own compact dual. -/
def Presentation (π : AG.G →* (E →L[ℂ] E)) (B : Pairing E H)
    (S : ScalarSection u ψ L) (T : ScalarSection u (reciprocal ψ) L') (Y : Sections UG) : Prop :=
  let Q := Shift.coefficients (dk := RG.dk) S.compact T.compact L.τ Z.j 1
  (∀ x y, Q x y = Cutoff.pairing RG.dk (S.compact x) (T.compact y)) ∧
  BMSZ.Analysis.StarExact.CompactSource RG.dk RG.native.K.subtype L.τ L'.τ Q ∧ Nonempty Y.Dual ∧
  Presents AG.dg (coefficients π B) Q (L.τ ∘ Z.j) (L.τ ∘ Z.ι) Y.τ

theorem Presentation.integralData {S : ScalarSection u ψ L} {T : ScalarSection u (reciprocal ψ) L'}
    (h : Presentation π B S T Y) : Z.IntegralData π B L Y := by
  obtain ⟨_,hQ,⟨d⟩,ht⟩ := h
  exact ⟨⟨L'.X,L'.τ,_,hQ⟩,d,ht⟩

end SiegelCharacter
end BMSZ.Theory.GoodIntegral.Directional

import CombUnipotent.Theory.MixedParameterLinearHaar

/-! # The normalized scalar attached to a painted linear diagram -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Segment
open MeasureTheory
open GLUnitary (parabolic inducing)
variable {q : Bool} {xs : DualPart} {hs : xs.SortedGE}
  {p : A.Paint q (diagram xs hs)} {I : Integration q xs}
  {X : Action (GLUnitary.Group q xs)}

def scalar (q : Bool) (p : A.Paint q (diagram xs hs)) : parabolic q xs → ℂ := by
  cases q
  · exact fun g ↦ ∏ i : Fin xs.length, if p.val.paint (xs.get i - 1) i = .d then
      GLUnitary.signDet _ (GLUnitary.block xs ℝ i g) else 1
  · exact fun _ ↦ 1

theorem scalar_eq (q : Bool) (p : A.Paint q (diagram xs hs)) (g : parabolic q xs) :
    scalar q p g = inducing q p g := by
  cases q
  · exact (GLUnitary.realCharacter_apply p g).symm
  · rfl

theorem unit (g : parabolic q xs) :
    Complex.normSq (scalar q p g) = 1 := by
  rw [scalar_eq]
  exact GLUnitary.inducing_norm q p g

theorem quaternion (p : TypeA.AH (diagram xs hs)) :
    GLUnitary.quaternionBlocks xs = xs.map (· / 2) ∧ ∀ g, scalar true p g = 1 :=
  ⟨GLUnitary.quaternionBlocks_eq p,fun _ ↦ rfl⟩

/-- An action realized by scalar functions. The sign is evaluated on
exactly the diagonal blocks of the columns ending in d. -/
structure Scalar (I : Integration q xs) (p : A.Paint q (diagram xs hs))
    (X : Action (GLUnitary.Group q xs)) where
  realize : X.V →L[ℂ] C(GLUnitary.Group q xs,ℂ)
  faithful : Function.Injective realize
  formula : ∀ (a : parabolic q xs) (g : GLUnitary.Group q xs) x,
    realize x (a*g) = (Real.sqrt (I.δ a) : ℂ) * scalar q p a * realize x g
  translate : ∀ g a x, realize (X.act g x) a = realize x (a*g)

end Segment

end BMSZ.Theory.MixedParameter

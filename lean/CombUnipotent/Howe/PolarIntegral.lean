import CombUnipotent.Howe.PolarAverage
import CombUnipotent.Howe.DualEquivalence

/-!
# Propagation on the actual two matrix quotients

Apply the same pure tensors to the left and right quotient maps.
The wave functions in both tensors are the normalized vacuum.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical InnerProductSpace
open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters
open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Analysis.Sharp
open scoped ComplexConjugate

variable {S A : ClassicalGroup} {Q : SchrödingerPair S A} {X : Theory.Action A.G}
  {m : Measure A.G} [m.IsHaarMeasure]
namespace IntegralModel

variable (D : IntegralModel Q X m)

def vacuumLeft (x : X.V) : D.left.V :=
  D.matrix.form.ker.mkQ (pureTensor x (Vacuum.vector Q.dim))

def vacuumRight (y : D.Y.V) : D.right.V :=
  D.matrix.form.flip.ker.mkQ (pureTensor y (Vacuum.vector Q.dim))

theorem vacuum_integrable (x : X.V) (y : D.Y.V) (s : S.G) :
    Integrable (fun g ↦ D.J (X.act g x) y * Q.ω.vacuum (s,g)) m := by
  have h := D.matrix.integrable x ((Symplectic.target Q.ω).act s (Vacuum.vector Q.dim))
    y (Vacuum.vector Q.dim)
  simp only [vacuum_translation] at h
  exact h

theorem vacuum_formula (x : X.V) (y : D.Y.V) (s : S.G) :
    Pairing.reduce D.matrix.form (D.left.act s (D.vacuumLeft x)) (D.vacuumRight y) =
      ∫ g, D.J (X.act g x) y * Q.ω.vacuum (s,g) ∂m := by
  change D.matrix.form ((Symplectic.target Q.ω).onTensor X.V s
    (pureTensor x (Vacuum.vector Q.dim))) (pureTensor y (Vacuum.vector Q.dim)) = _
  rw [Positive.Target.onTensor_pure,D.matrix.formula]
  simp only [vacuum_translation]
  rfl

theorem vacuum_coefficient {χ : A.native.K → ℂ} {x : X.V} {y : D.Y.V}
    (h : PolarPositive A χ (fun g ↦ D.J (X.act g x) y)) (hm : MatchesVacuum Q χ) :
    PolarPositive S Q.targetCharacter (fun s ↦ Pairing.reduce D.matrix.form
      (D.left.act s (D.vacuumLeft x)) (D.vacuumRight y)) := by
  simp only [vacuum_formula]
  exact polar_average Q h hm (D.vacuum_integrable x y)

theorem vacuum_propagation {χ : A.native.K → ℂ}
    (h : HasPolar Q.source X χ) (hm : MatchesVacuum Q χ) :
    HasPolar Q.target D.left Q.targetCharacter := by
  obtain ⟨Y,J,b,x,y,h⟩ := h
  have f : PolarPositive A χ (fun g ↦ D.J (X.act g x) (b.changeDual D.paired y)) := by
    simp only [b.changeDual_pair D.paired]
    exact h
  exact ⟨D.right,_,D.pairing,_,_,D.vacuum_coefficient f hm⟩

theorem vacuum_nonzero {χ : A.native.K → ℂ}
    (h : HasPolar Q.source X χ) (hm : MatchesVacuum Q χ) : Nontrivial D.left.V :=
  (D.vacuum_propagation h hm).nontrivial (character_ne_zero Q.targetCharacter)

end IntegralModel
end BMSZ.Howe.SmoothTower

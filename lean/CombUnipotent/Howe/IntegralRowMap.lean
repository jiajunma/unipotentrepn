import CombUnipotent.Howe.IntegralIsometry

/-!
# The induced map of twisted integral steps

Use the two character corrections in the actual row formula.
The same map on the first factor represents the lift before and
after projection to the integral quotient.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters


open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul

variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))
  {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
  {X Y : Action (SourceGroup p).G} {m n : Measure (SourceGroup p).G}
  [m.IsHaarMeasure] [n.IsHaarMeasure]
  (D : StepData p Q X m) (F : StepData p Q Y n)
  (f : X.V →L[ℂ] Y.V) (hf : X.Intertwines Y f)

theorem before_intertwines (hf : X.Intertwines Y f) :
    (beforeAction p X).Intertwines (beforeAction p Y) f :=
  intertwines_before p f hf

def stepMap : (afterIntegral p D).V →L[ℂ] (afterIntegral p F).V :=
  D.integralMap F f (before_intertwines p f hf)

theorem stepMap_intertwines :
    (afterIntegral p D).Intertwines (afterIntegral p F) (stepMap p D F f hf) := by
  intro t z
  let r := D.integralMap F f (before_intertwines p f hf)
  change r ((post p).val t • D.left.act t z) = (post p).val t • F.left.act t (r z)
  exact (map_smul r _ _).trans (congrArg ((post p).val t • ·)
    (D.integralMap_intertwines F f (before_intertwines p f hf) t z))

theorem stepMap_class (z : CompletedTensor X.V (Model Q.dim)) :
    stepMap p D F f hf (D.matrix.form.ker.mkQ z) = F.matrix.form.ker.mkQ (Q.tensorMap f z) := rfl

theorem stepMap_projection [PolynormableSpace ℂ X.V] [PolynormableSpace ℂ Y.V]
    (z : (calculation p Q X).V) :
    stepMap p D F f hf (D.projection z) = F.projection (calculationMap p Q f hf z) :=
  D.integralMap_projection F f (before_intertwines p f hf) z

theorem stepMap_injective (hi : Function.Injective f) : Function.Injective (stepMap p D F f hf) :=
  D.integralMap_injective F f (before_intertwines p f hf) hi

theorem stepMap_surjective (hs : Function.Surjective f) :
    IsOpenMap (stepMap p D F f hf) ∧ Function.Surjective (stepMap p D F f hf) :=
  D.integralMap_surjective F f (before_intertwines p f hf) hs

theorem stepMap_short_exact {Z : Action (SourceGroup p).G} {l : Measure (SourceGroup p).G}
    [l.IsHaarMeasure] (L : StepData p Q Z l) (g : Y.V →L[ℂ] Z.V) (hg : Y.Intertwines Z g)
    (hi : Function.Injective f) (hs : Function.Surjective g)
    (h : Function.Exact f g) (u : Unitarizable Y) :
    Function.Injective (stepMap p D F f hf) ∧
    Function.Exact (stepMap p D F f hf) (stepMap p F L g hg) ∧
    Function.Surjective (stepMap p F L g hg) ∧ IsOpenMap (stepMap p F L g hg) :=
  D.integralMap_short_exact F L f (before_intertwines p f hf)
    g (before_intertwines p g hg) hi hs h (unitary_twist (pre p) u)

end BMSZ.Howe.SmoothTower

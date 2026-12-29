import CombUnipotent.Howe.ProjectionDetection
import CombUnipotent.Howe.StepAgreement

/-!
# The simple head on the integral projection itself

For the native pair the Howe assertion is proved on the full lift.
Pass to the given quotient by its open projection and identify the
kernel with the unique maximal proper closed subrepresentation. The
statement does not assert that the kernel is trivial.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul

variable {S A : ClassicalGroup} {Q : SchrödingerPair S A} {X : Action A.G}
  {m : Measure A.G} [m.IsHaarMeasure] (D : IntegralModel Q X m)

theorem integral_head (s : X.Simple) (u : Unitarizable D.left) (n : Nontrivial D.left.V) :
    D.left.Simple ∧
    ∀ N : Invariant (full Q.ω (operators X)), MaximalIn (whole (full Q.ω (operators X))) N ↔
      N.val = D.projection.ker := by
  have := D.paired.left.poly
  have := s.1
  have t := D.simple s u n
  exact ⟨t,simple_kernel (Z := Q.fullObject (operators X)) (Y := D.left)
    (Q.full_kernel D.paired.left s.2) t D.projection_equivariant D.projection_onto
    D.projection_open⟩

theorem integral_kernel_unique [PolynormableSpace ℂ X.V] (s : X.Simple) (u : Unitarizable D.left)
    (n : Nontrivial D.left.V) {Y : Action S.G} (t : Y.Simple)
    {q : (Q.fullObject (operators X)).V →L[ℂ] Y.V}
    (he : (Q.fullObject (operators X)).Intertwines Y q)
    (hs : Function.Surjective q) (ho : IsOpenMap q) : q.ker = D.projection.ker := by
  have := s.1
  have k := Q.full_kernel D.paired.left s.2
  have h := simple_kernel (Z := Q.fullObject (operators X)) (Y := Y) k t he hs ho
  let N := kernel (t := full Q.ω (operators X)) (r := operators Y) (q := q) he
  exact ((integral_head D s u n).2 N).mp ((h N).mpr rfl)

/-- The extra increment in the source convergence condition is needed
for the positivity argument. The bound in Proposition 6.12 by itself
will be used separately. -/
theorem positive_head (s : X.Simple) (u : Unitarizable X)
    (hs : A.sig.kind.nu A.sig.dim + A.sig.kind.extra ≤ S.sig.dim)
    (ho : Overconvergent S A (operators X) D.J) (n : Nontrivial D.left.V) :
    Unitarizable D.left ∧ D.left.Simple ∧
    ∀ N : Invariant (full Q.ω (operators X)), MaximalIn (whole (full Q.ω (operators X))) N ↔
      N.val = D.projection.ker := by
  have b := (form_iff D.left).mpr (SchrödingerPair.unitary_change_pairing D.matrix
    D.paired D.paired hs ((form_iff X).mp u) ho)
  exact ⟨b,integral_head D s b n⟩

end BMSZ.Theory.Paper.Howe

import CombUnipotent.Howe.JointDirect
import CombUnipotent.Howe.JointReverse
import CombUnipotent.Howe.WeylActualImages
import CombUnipotent.Theory.JAMSPacket

/-!
# Joint tests for the six real types

The only chart condition is on each individual group. For every
normalized Schrödinger pair in the rank range, transport the tests
to the weak derivatives on the full Schwartz space.
-/

noncomputable section
namespace BMSZ.Howe.JointTest
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open Analysis Analysis.RootDensity Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment Fock
open BMSZ.AC BMSZ.Howe.CenterTransfer Theory.GoodOscillator BMSZ.Theory.Paper.Howe
open UniversalEnvelopingAlgebra TensorChart
attribute [local instance 2000] LieRing.ofAssociativeRing
variable {S A : ClassicalGroup} {B B' : Type}
  [Ring B] [Algebra ℂ B] [Ring B'] [Algebra ℂ B']
  {D : Directions S.G B} {D' : Directions A.G B'}
  {v : Realization S D} {v' : Realization A D'}
  {Z Z' : Type} {C : Center S.sig Z B} {C' : Center A.sig Z' B'}
  (H : v.HarishChandra C) (H' : v'.HarishChandra C')

open BMSZ.Theory.Paper.JAMS
attribute [local instance] Analysis.Symplectic.Two.model_poly Theory.GoodOscillator.separates

def NormalizedChart : Prop :=
  if family S.sig.kind = .orthogonal then
    ∃ o : Orthogonal S.space S.sig.dim, OrthogonalChart o (skewElement v) H.roots
  else
    ∃ s : Symplectic S.space S.sig.dim, SymplecticChart s (skewElement v) H.roots

theorem dual_order (s a : Signature) (hd : a.kind = s.kind.dual) :
    (family s.kind = .orthogonal ∧ family a.kind ≠ .orthogonal ∧ orthDim s a = s.dim) ∨
    (family s.kind ≠ .orthogonal ∧ family a.kind = .orthogonal ∧ orthDim s a = a.dim) := by
  rw [hd]
  cases e : s.kind <;> simp [orthDim,e,family,Kind.dual]

theorem actual_tests (P : SchrödingerPair S A) (hr : A.sig.dim/2 ≤ S.sig.dim/2)
    (a : NormalizedChart H) (b : NormalizedChart H') :
    CenterTransfer.Tests H H' (v.action (weak_left P)) (v'.action (weak_right P)) := by
  let : Nontrivial (Analysis.Model P.dim) :=
    ⟨_,_,Analysis.Heisenberg.vector_nonzero P.dim⟩
  rw [left_chart_action,right_chart_action]
  unfold NormalizedChart at a b
  rcases dual_order _ _ P.dual with ⟨ha,hb,hm⟩|⟨ha,hb,hm⟩
  · rw [ite_eq_left ha] at a
    rw [ite_eq_right hb] at b
    obtain ⟨_,a⟩ := a
    obtain ⟨_,b⟩ := b
    exact direct_tests H H' P.model.howe hr (schrodingerCCR P) hm a b
  rw [ite_eq_right ha] at a
  rw [ite_eq_left hb] at b
  obtain ⟨_,a⟩ := a
  obtain ⟨_,b⟩ := b
  exact reverse_tests H H' P.model.howe hr (schrodingerCCR P) hm a b

end BMSZ.Howe.JointTest

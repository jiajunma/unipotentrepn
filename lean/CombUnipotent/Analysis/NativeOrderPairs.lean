import CombUnipotent.Analysis.NativeTwistDual
import CombUnipotent.Analysis.NativeFirstLift
import CombUnipotent.Analysis.NativeScalarDouble
import CombUnipotent.Analysis.NativeRallisFull
import CombUnipotent.Analysis.ConvergentUnit

/-! # The normalized pairs of the two successive integrals in JAMS 7.4 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory QuotientDual RootDensity Symplectic Heisenberg Sharp
open Two ActualMargins

variable {S A U R : ClassicalGroup} {l m n : ℕ}
  {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]

/-- The outer integrand can be given as a reduced coefficient of the
inner average. Keep its actual bilinear form on the completed tensors. -/
theorem SchrödingerPair.integral_of_coefficient (P : SchrödingerPair S A)
    {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (V →L[ℂ] V)} {J : Pairing E V}
    {C : A.G → Pairing E V} {dg : Measure A.G} [dg.IsHaarMeasure] {a b c}
    (I : MatrixIntegral dg C (fun h ↦ P.ω.coeff (1,h)) a b c)
    (p : Contragredient P.source π σ J) (he : ∀ g x y, C g x y = J (π g x) y) :
    Contragredient P.target ((Symplectic.target P.ω).onQuotient I)
      ((Symplectic.target P.ω).onRight I) (Pairing.reduce I.form) := by
  have : C = coefficients π J := by
    funext g
    ext x y
    exact he g x y
  subst C
  exact P.integral_contragredient I p

namespace Diagram
variable (d : Diagram S A U R l m n) (p : Block.StandardDiagram d)

def startPair : SchrödingerPair S A :=
  ⟨p.middle,p.source,d.src,l,d.first,d.D,
    ((Block.standard_iff p.middle p.source p.target p.large).mp p).1⟩

def finishPair : SchrödingerPair U S :=
  ⟨p.target,p.middle,by rw [d.tgt]; cases S.sig.kind <;> rfl,m,d.second,d.D',
    ((Block.standard_iff p.middle p.source p.target p.large).mp p).2.1⟩

/-- The lift of the trivial line uses the descended oscillator and the
same pairing as in the reverse order of integration. -/
theorem scalar_contragredient {a b c} (I : d.ScalarIntegral p a b c) :
    Contragredient p.large ((Symplectic.target (d.linearOscillator p)).onQuotient I)
      ((Symplectic.target (d.linearOscillator p)).onRight I) (Pairing.reduce I.form) :=
  letI := S.linearPart.haar
  (d.scalarPair p).integral_contragredient I
    ⟨scalar_cw S.linear_cover,scalar_cw S.linear_cover,unit_paired S.linearPart⟩

end Diagram
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

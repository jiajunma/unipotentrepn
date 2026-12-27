import CombUnipotent.Analysis.IntegralCycleFamilyPadding

/-! # The two actual estimates in one doubling diagram -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

variable {S A U R : ClassicalGroup} {xs : DualPart} {s : Kind} {q p : Signs}
  {l m n : ℕ} (d : ClassicalGroup.Diagram S A U R l m n)
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {π : A.G →* (X →L[ℂ] X)} {γ : UnitaryCharacter A.G} {w : MarkedCycle}
  {C : InductionStep.Associated.{0} S.G} {D : InductionStep.Associated.{0} U.G}

theorem dimension (A : ClassicalGroup) (h : (A.sig.p,A.sig.q) = q) :
    finrank ℂ A.V = q.1 + q.2 := by
  rw [A.rank,← h]
  rfl

theorem doubled_dimension (h : Setup s xs q) (hU : (U.sig.p,U.sig.q) = finalSig s xs q) :
    (doubledOrbit s xs (q.1+q.2)).sum = finrank ℂ U.V := by
  rw [dimension U hU,h.good.doubled_size h.part h.size]
  simp only [finalSig,SYD.eqPair,Prod.fst_add,Prod.snd_add]
  omega

/-- Supply both upper bounds of a single diagram. The second bound reads
the particular first integral quotient chosen in the test. -/
theorem diagram (a : d.Phases)
    (h : Setup s xs q) (hk : S.sig.kind = s)
    (hA : (A.sig.p,A.sig.q) = q) (hS : (S.sig.p,S.sig.q) = p)
    (he : p.1 + p.2 = xs.sum) (hU : (U.sig.p,U.sig.q) = finalSig s xs q)
    (hC : interpretation a.middle xs C)
    (hD : interpretation a.target (doubledOrbit s xs (q.1+q.2)) D)
    (hu : Layers.Admits A.dk A.native.K.subtype (γ.twist π))
    (hw : onOrbit a.source (DualPart.momentDescent xs (q.1+q.2)) (γ.twist π) w)
    (J : Pairing X Y) (μ : ℝ) :
    d.Bounds γ C D π J μ (MYD.formula s xs q p w) (secondMap s xs q p) := by
  have hM := (dimension S hS).trans he
  have hT : S.sig.kind = U.sig.kind.dual := by rw [d.tgt,dual_dual]
  have hY := d.tgt.trans (congrArg Kind.dual hk)
  have hp : Partition (BMSZ.Orbit.orthogonal S.sig.kind) xs := hk.symm ▸ h.part
  have hr := h.good.1
  rw [← dimension A hA] at hw hr
  have b := bound a.middle a.source d.src d.D
    (a.first.normalized a.middle.standard a.source.standard (.inl d.src)) hp hr hM.symm hu hw
  rw [hk,hA,hS] at b
  refine ⟨Bound.upper a.middle d.src hC b,?_⟩
  intro Z z hz _ _
  have hI := Bound.input a.middle d.src (Z.I.source.step 1) hC b hz
  have hdrop (i : ℕ) :
      (xs.drop i).sum =
        ((DualPart.momentDescent (doubledOrbit s xs (q.1+q.2)) (finrank ℂ S.V)).drop i).sum := by
    rw [hM,h.good.doubled_descent h.part]
    exact padded xs i
  have hF := reindex hdrop a.middle hI
  have hf := (h.good.doubled_good h.part).1
  rw [← hM] at hf
  have hd := (h.good.induced h.part h.size).valid
  rw [← hY] at hd
  have b' := bound a.target a.middle hT d.D'
    (a.second.normalized a.target.standard a.middle.standard (.inl hT)) hd hf
    (doubled_dimension h hU) (quotient_domain d.first (Z.I.source.step 1)) hF
  rw [hY,hS,hU] at b'
  exact Bound.upper a.target hT hD b'

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds

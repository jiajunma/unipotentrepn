import CombUnipotent.Theory.GoodIntegralFullLeg

/-! # Two full theta lifts before any integral reduction -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.FullBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

variable {S A U R : ClassicalGroup} {xs : DualPart} {s : Kind} {q p : Signs}
  {l m n : ℕ} (d : ClassicalGroup.Diagram S A U R l m n)
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X]
  {π : A.G →* (X →L[ℂ] X)} {w : MarkedCycle}

abbrev twice (π : A.G →* (X →L[ℂ] X)) :=
  Symplectic.full d.second (Symplectic.full d.first π)

/-- The second source here is the whole first lift. No estimate
or identification of its surviving integral quotient is needed. -/
theorem diagram (a : d.Phases) (h : Setup s xs q) (hk : S.sig.kind = s)
    (hA : (A.sig.p,A.sig.q) = q) (hS : (S.sig.p,S.sig.q) = p)
    (he : p.1 + p.2 = xs.sum) (hU : (U.sig.p,U.sig.q) = finalSig s xs q)
    (hu : Layers.Admits A.dk A.native.K.subtype π)
    (hw : onOrbit a.source (DualPart.momentDescent xs (q.1+q.2)) π w) :
    ∃ v z, onOrbit a.middle xs (Symplectic.full d.first π) v ∧
      v ≤ MYD.formula s xs q p w ∧
      onOrbit a.target (doubledOrbit s xs (q.1+q.2)) (twice d π) z ∧
      z ≤ secondMap s xs q p v := by
  have hM := (FamilyBounds.dimension S hS).trans he
  have hT : S.sig.kind = U.sig.kind.dual := by rw [d.tgt,dual_dual]
  have hY := d.tgt.trans (congrArg Kind.dual hk)
  have hp : Partition (BMSZ.Orbit.orthogonal S.sig.kind) xs := hk.symm ▸ h.part
  have hr := h.good.1
  rw [← FamilyBounds.dimension A hA] at hw hr
  have b := bound a.middle a.source d.src d.D
    (a.first.normalized a.middle.standard a.source.standard (.inl d.src)) hp hr hM.symm hu hw
  rw [hk,hA,hS] at b
  obtain ⟨v,hv,h₁⟩ := orbit a.middle d.src b
  have hdrop (i : ℕ) :
      (xs.drop i).sum =
        ((DualPart.momentDescent (doubledOrbit s xs (q.1+q.2)) (finrank ℂ S.V)).drop i).sum := by
    rw [hM,h.good.doubled_descent h.part]
    exact padded xs i
  have hf := (h.good.doubled_good h.part).1
  rw [← hM] at hf
  have hd := (h.good.induced h.part h.size).valid
  rw [← hY] at hd
  have b' := bound a.target a.middle hT d.D'
    (a.second.normalized a.target.standard a.middle.standard (.inl hT)) hd hf
    (doubled_dimension h hU) (full_domain d.first) (reindex hdrop a.middle hv)
  rw [hY,hS,hU] at b'
  obtain ⟨z,hz,h₂⟩ := orbit a.target hT b'
  exact ⟨v,z,hv,h₁,hz,h₂⟩

end BMSZ.Theory.GoodIntegral.FullBound

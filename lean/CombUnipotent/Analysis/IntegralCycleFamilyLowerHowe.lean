import CombUnipotent.Analysis.IntegralCycleFamilyLowerCompact
import CombUnipotent.Analysis.IntegralFockNativeCovariance

/-! # The smaller quaternionic full lifts from standard Howe inputs -/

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

namespace Lower

open Fock.Analytic
section

variable {S : ClassicalGroup} {H X : Type} [Group H] [TopologicalSpace H] [AddCommGroup X] [Module ℂ X]
  [TopologicalSpace X] [IsTopologicalAddGroup X] [PolynormableSpace ℂ X]
  [FirstCountableTopology X] {l : ℕ}
  (A : Heisenberg.Oscillator (S.G × H) l) (r : H →* (X →L[ℂ] X))

theorem admits : Layers.Admits S.dk S.native.K.subtype (Symplectic.full A r) := by
  have hs (x : Lift A r) : Continuous fun k : S.native.K ↦ Symplectic.full A r (k.val)⁻¹ x :=
    full_strong r A continuous_subtypeVal.inv x
  have : IsClosed (differences A r : Set (CompletedTensor X (Model l))) :=
    StarExact.relations_closed (fun h ↦ CompletedTensor.map (r h) (Symplectic.source A h))
  have : T2Space (Lift A r) :=
    inferInstanceAs (T2Space (CompletedTensor X (Model l) ⧸ differences A r))
  exact ⟨inferInstance,inferInstance,this,hs,accepts_quotient
    (dk := S.dk) (Positive.Target.rel r (Symplectic.source A))
    (σ := Symplectic.full A r) (i := fun k : S.native.K ↦ k.val⁻¹) hs⟩

end

variable {AG UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : ClassicalGroup.Family AG UG RG s xs q} {I : Type}
  (Z : F.Residue I)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [FirstCountableTopology E]
  (π : AG.G →* (E →L[ℂ] E))

omit [FirstCountableTopology E] in
/-- On a lower full lift the weak differential is covariant by the
compact adjoint identity for the actual lifted curves. -/
theorem covariance (i : I) : PolynomialImage.Covariant (src UG (Z.H i))
    (compact (Z.phase i).middle.standard.line)
    ((Z.H i).native.paths (Z.phase i).middle.finite) (Z.H i).native.K.subtype
    (Symplectic.full (Z.d i).first π) := by
  have := separating_lift (Z.d i).first π
  intro D k z x
  exact (Z.H i).native.covariance (Z.phase i).middle.finite D
    (full_strong π (Z.d i).first continuous_id) k z x

/-- The first full lift admits an ordinary good filtration. The
second full lift requires no separate Harish-Chandra hypothesis. -/
structure Howe (π : AG.G →* (E →L[ℂ] E)) (i : I) : Prop where
  good : ∃ L, Layers.Good ((Z.H i).native.paths (Z.phase i).middle.finite)
    (Z.H i).native.K.subtype (⇑(Symplectic.full (Z.d i).first π)) L

set_option maxHeartbeats 1400000 in
/-- The smaller lifts in Lemma 7.9(d) have the actual graded presentation
used by the boundary argument. -/
theorem smaller (hC : s = .Cstar) (a : UG.CoverData) (i : I) (h : Howe Z π i) :
    Smaller.{_,_,_,_,_,0,0,0,0} (UG.native.paths a.finite) UG.native.K.subtype
      xs.sum (Z.lifts π i) := by
  have hd : (Z.H i).sig.kind = UG.sig.kind.dual := by
    rw [(Z.d i).tgt,dual_dual]
  have hs := F.final
  rw [hC] at hs
  have ha := admits (S := Z.H i) (Z.d i).first π
  obtain ⟨L,g⟩ := h.good
  have := ha.separated
  have hc : @CompleteSpace (Lift (Z.d i).first π) (IsTopologicalAddGroup.rightUniformSpace _) :=
    QuotientAddGroup.completeSpace_right _
      (Positive.Target.rel π (Symplectic.source (Z.d i).first)).toAddSubgroup
  have hm := InductionStep.admissible (dk := (Z.H i).dk) (i := (Z.H i).native.K.subtype)
    (t := Symplectic.full (Z.d i).first π) hc ha.strong (g.countableTypes.irreducible hc)
  exact groups (Z.phase i).target (Z.phase i).middle (Z.d i).D'
    ((Z.phase i).second.normalized (Z.phase i).target.standard
      (Z.phase i).middle.standard (.inl hd)) (size hs (Z.size i)) ha g
    (extension (Z.phase i).middle UG (Z.kind i) ha g (covariance Z π i)) hm (Z.size i)

end Lower

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds

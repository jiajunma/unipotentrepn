import CombUnipotent.Howe.AlgebraicGeneration
import CombUnipotent.Howe.AlgebraicLeading
import CombUnipotent.Howe.ClassicalPhases
import CombUnipotent.Howe.FockSymbols

/-!
# The two graded comparisons and the two raising operations

The source acts by postcomposition on the polarized coordinate. Its
compact invariants are raised by the target action. The other raising
operation uses the source moment map with its negative sign.
-/

noncomputable section
namespace BMSZ.AC.Model
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {Y U Z' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z'] [Module ℂ Z']

open Orbits Howe

attribute [local instance] testTopology testAdd

variable (Z : Model s t α β b)

theorem source_slots (n : ℕ) : InvariantUnder (weakAction Z.sourceReal) (Slot ι n) :=
  Z.source_grade n

theorem target_slots (n : ℕ) : InvariantUnder (weakAction Z.targetReal) (Slot ι n) :=
  Z.target_grade n

theorem source_stable {L} (h : Z.BySource L) : InvariantUnder (weakAction Z.sourceReal) L :=
  fun k ↦ h.1 k.val

theorem target_stable {L} (h : Z.ByTarget L) : InvariantUnder (weakAction Z.targetReal) L :=
  fun k ↦ h.1 k.val

variable [TopologicalSpace s.realCompact] [IsTopologicalGroup s.realCompact]
  [TopologicalSpace t.realCompact] [IsTopologicalGroup t.realCompact]

theorem algebraic_grade_model (hs : ClassicalCover s) (ht : ClassicalCover t)
    (cs : CompactCoordinates s) (ct : CompactCoordinates t) :
    ∃ Y : ∀ d, (P.phases Q Z.chart.dual).Grade d ≃ₗ[ℂ] Slot ι d,
      (P.phases_post Q Z.chart.dual).Models Z.source_slots Y ∧
      (P.phases_pre Q Z.chart.dual).Models Z.target_slots Y ∧
      (∀ L, Z.ByTarget L → (P.phases_post Q Z.chart.dual).Raises Y L) ∧
      (∀ L, Z.BySource L → (P.phases_pre Q Z.chart.dual).Raises Y L) := by
  obtain ⟨c⟩ := Coordinates.of_range (P := P.phases Q Z.chart.dual)
    Z.chart.injective fun x ↦ by rw [Z.onto]; exact (P.phases_neg_eq Q Z.chart.dual x).symm
  obtain ⟨r⟩ := Z.source_motion hs cs
  obtain ⟨u⟩ := Z.target_motion ht ct
  refine ⟨c.polynomialGrade,c.algebraic_models _ r _,c.algebraic_models _ u _,?_,?_⟩
  · intro L hl
    apply c.algebraic_raises _ r
    intro q hq
    obtain ⟨v,hv⟩ := leading_target Z.chart Z.oscillator Z.onto hq
    exact ⟨_,hv,hl.2 (HC.direction P v),fun k p ↦ DFunLike.congr_fun
      (Z.actions.left Z.oscillator Z.chart.dual Z.onto k.val (traceDirection P v).val).eq p⟩
  intro L hl
  apply c.algebraic_raises _ u
  intro q hq
  obtain ⟨v,hv⟩ := leading_source Z.chart Z.oscillator Z.onto hq
  exact ⟨_,hv,hl.2 (HC.direction Q v),fun k p ↦ DFunLike.congr_fun
    (Z.actions.right Z.oscillator Z.chart.dual Z.onto
      (of_pullback α β Z.src) k.val (traceDirection Q v).val).eq p⟩

end BMSZ.AC.Model

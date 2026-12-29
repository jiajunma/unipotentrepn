import CombUnipotent.Howe.SmoothTensors
import CombUnipotent.Analysis.NativeFullChains

/-!
# Exact range on compact-finite vectors

The pure classes of the polynomial module are target-finite. Their
image contains all compact-finite vectors by admissibility, using
density of the two input spaces and stability of polynomial vectors.
-/

noncomputable section
namespace BMSZ.AC.Model
open Module Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open Analysis.Symplectic Analysis.Heisenberg Fock.Schrodinger
open Analysis.StarExact.Decay Analysis.QuotientDual
open ClassicalSpace ClassicalSpace.PolarOrbit
open Cycle.Stabilizer.SquareRoot ClassicalGroup
open scoped TensorProduct

variable {S A : ClassicalGroup} {E F X Y : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

variable {P : SchrödingerPair S A} {ι : Type} [Fintype ι]
  [Algebra (Poly A.V) (Pol ι)] [Algebra (Poly S.V) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V)} {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
  {a : ClassicalLift.Points A → Pol ι → Pol ι}
  {b : TargetMove (Poly A.V) (Poly S.V) (ClassicalLift.Points S) a}
  {Z : Model (ClassicalLift.source S A) (ClassicalLift.target S A) α β b}
  {e : Pol ι ≃ₗ[ℂ] vacuumPart P}
  {π : A.G →* (E →L[ℂ] E)}
  {M : HC (ClassicalLift.source S A) X} {j : X →ₗ[ℂ] E}

variable (he : Z.VacuumMap (Fock.Schrodinger.op P.model.basis) (Analysis.Vacuum.vector P.dim) e)
  (hx : RealizesFinite P.source π M j)
  (hv : Cycle.Stabilizer.VacuumSquares (ClassicalLift.source S A) (ClassicalLift.target S A)
    A.space.gradingSignature S.space.gradingSignature)

open MeasureTheory Analysis

attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right
  Two.model_poly CompletedTensor.polynormable polynormable_quotient

theorem VacuumMap.embedding_dense (_he : Z.VacuumMap (Fock.Schrodinger.op P.model.basis) (Analysis.Vacuum.vector P.dim) e) :
    DenseRange (vacuumEmbedding e) := by
  refine (Z.vacuum_dense P.model.basis).mono ?_
  intro v hv
  obtain ⟨p,hp⟩ := e.surjective ⟨v,hv⟩
  exact ⟨p,congrArg Subtype.val hp⟩

theorem smoothMap_range (hπ : CasselmanWallach P.source π) :
    LinearMap.range (smoothMap he hx hv) = FinitePart S (full P.ω π) := by
  have := hπ.poly
  have := hπ.count
  have h := P.full_smooth π
  have : T2Space (Analytic.Lift P.ω π) := h.separated
  have : FirstCountableTopology (Analytic.Lift P.ω π) := h.count
  have : BaireSpace (Analytic.Lift P.ω π) := baire_of_complete h.complete
  have hK := P.polynomial_orbits (φ := vacuumEmbedding e) (R := Z.oscillator)
    (LinearMap.ker_eq_bot.mpr Z.chart.injective) Z.onto
    ((vacuumPart P).subtype_injective.comp e.injective) he.one he.op
  apply le_antisymm
  · have hh : ⊤ ≤ (FinitePart S (full P.ω π)).comap (smoothMap he hx hv) := by
      rw [← Z.spans M]
      apply Submodule.span_le.mpr
      rintro _ ⟨p,x,rfl⟩
      rw [SetLike.mem_coe,Submodule.mem_comap,smoothMap_apply]
      exact Analytic.finite_pure P.ω π (hK p).2.1 (j x)
    rintro _ ⟨w,rfl⟩
    exact hh (Submodule.mem_top (x := w))
  refine Analytic.finite_in_subspace P.ω π he.embedding_dense hπ.toSmoothModerate.compact_dense
    (fun y ↦ (h.strong y).comp continuous_subtypeVal) (P.full_admissible hπ)
    (fun p ↦ (hK p).2.1) (fun p ↦ (hK p).2.2) _ ?_
  intro p y hy
  obtain ⟨x,rfl⟩ := (show y ∈ LinearMap.range j by rw [hx.image]; exact hy)
  exact ⟨Z.q M p x,smoothMap_apply he hx hv p x⟩

end BMSZ.AC.Model

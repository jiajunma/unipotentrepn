import CombUnipotent.Howe.HistoryProjection
import CombUnipotent.Howe.ProjectsFinite

/-!
# The projection for a fixed algebraic full lift

Uniqueness in the given coordinates identifies both actions needed to
use the polynomial projection. The receiver and its map may already
have been specified by the previous row.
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
  (Z : Model (ClassicalLift.source S A) (ClassicalLift.target S A) α β b)
  {π : A.G →* (E →L[ℂ] E)}

theorem history_arrow (h : CasselmanWallach P.source π)
    {M : HC (ClassicalLift.source S A) X} (hl : M.FiniteLength)
    {j : X →ₗ[ℂ] E} (hj : HC.ProjectsFinite P.source π M j)
    {T : HC (ClassicalLift.target S A) (Z.Full M)} (ht : Z.Realizes M T) :
    T.FiniteLength ∧
    ∃ e : Pol ι ≃ₗ[ℂ] vacuumPart P,
      Z.VacuumMap (Fock.Schrodinger.op P.model.basis) (Analysis.Vacuum.vector P.dim) e ∧
    ∃ l : Z.Full M →ₗ[ℂ] _,
      HC.ProjectsFinite P.target (full P.ω π) T l ∧
      ∀ p x, l (Z.q M p x) = Analytic.pure P.ω π (e p).val (j x) := by
  obtain ⟨N',hn',f,hf⟩ := hj
  obtain ⟨e,he,N,hn,hnl,_,_,_,U,hu,_,_,_,hstep⟩ := Z.history_projection h
  have heq := (source_coordinates P h).unique ⟨hn',(f.length hl).2⟩ ⟨hn,hnl⟩
  subst N'
  obtain ⟨T',ht',hT,_,g,_,_,_,hg,_⟩ := hstep X M hl f
  have eq := Z.realization_unique ht' ht
  subst T'
  refine ⟨hT,e,he,(FinitePart S (full P.ω π)).subtype.comp g.p,⟨U,hu,g,fun _ ↦ rfl⟩,?_⟩
  intro p x
  rw [← hf]
  exact hg p x

end BMSZ.AC.Model

import CombUnipotent.AC.NativeSquares
import CombUnipotent.AC.NativeSymbols
import CombUnipotent.AC.RealizedLength

/-! # The finite length action on the quotient by all native generators -/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open Analysis.Symplectic Analysis.Heisenberg Fock.Schrodinger
open ClassicalSpace ClassicalSpace.PolarOrbit
open Cycle.Stabilizer Cycle.Stabilizer.SquareRoot
open scoped TensorProduct

variable {S A : ClassicalGroup} (P : ClassicalGroup.SchrödingerPair S A)
  {ι : Type} [Fintype ι]
  [Algebra (Poly A.V) (Pol ι)] [Algebra (Poly S.V) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V)} {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
  {a : ClassicalLift.Points A → Pol ι → Pol ι}
  {b : TargetMove (Poly A.V) (Poly S.V) (ClassicalLift.Points S) a}
  (Z : Model (ClassicalLift.source S A) (ClassicalLift.target S A) α β b)
  (e : Pol ι ≃ₗ[ℂ] vacuumPart P)
  {X : Type} [AddCommGroup X] [Module ℂ X] (M : HC (ClassicalLift.source S A) X)

variable [SMulCommClass (Poly A.V) (Poly S.V) (Pol ι)]
  [IsScalarTower ℂ (Poly A.V) (Pol ι)] [IsScalarTower ℂ (Poly S.V) (Pol ι)]
  [SMulCommClass (Poly A.V) ℂ (Pol ι)]

variable {P Z e} (h : Z.VacuumMap (Fock.Schrodinger.op P.model.basis)
  (Analysis.Vacuum.vector P.dim) e)

include h in
theorem Native.lifted (hm : M.FiniteLength) :
    Native.Result P Z e M (nativeRelations P Z M) := by
  obtain ⟨hs,ht⟩ := actual_sheets P.dual Z.chart.dual
  have hv := Native.squares P.dual Z.chart.dual
  obtain ⟨T₀,hr,hl⟩ := Z.algebraic_length hs ht hv X M hm
  rw [← h.native_presentation M]
  let E := h.quotient M
  let T := T₀.along E
  have hk (k) : T.K k = h.K M k := by
    change E.conj (T₀.K k) = E.conj (Z.K M k)
    rw [hr.1]
  have hd (B) : T.D B = h.D M B := by
    change E.conj (T₀.D B) = E.conj (Z.D M B)
    rw [hr.2]
  have hg := h.graded_native M hs T (funext hk) hd
  obtain ⟨F⟩ := HC.filtration_nonempty hm
  refine ⟨T,T₀.length_along E hl,⟨T₀,E,hr,T₀.respects_along E,h.quotient_apply M⟩,
    ?_,?_,hg,F,hg F⟩
  · intro k u
    refine ⟨_,h.native_compact.2 k u,fun x ↦ ?_⟩
    let g := ClassicalLift.compactLift P.target.standard.line k
    exact (LinearMap.congr_fun (hk g) (Z.vacuumClass e M u x)).trans (h.K_class M g u x)
  intro B u x
  exact (LinearMap.congr_fun (hd B) (Z.vacuumClass e M u x)).trans (h.D_class M B u x)

end BMSZ.AC

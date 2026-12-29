import CombUnipotent.Howe.AlgebraicHistory

/-!
# A full polynomial quotient with both prescribed signs

Use the chosen source map in the formula on pure classes. Both signs
change module structures without changing this formula.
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

open Analysis.RootDensity Theory Theory.GoodTower Theory.InducedUnitary
open BMSZ.Howe.SmoothTower

theorem signed_arrow {B : Action A.G} [PolynormableSpace ℂ B.V]
    (h : CasselmanWallach P.source (operators B))
    {χ : UnitaryCharacter A.G} (hχ : ∀ g, χ.val g * χ.val g = 1)
    {ψ : UnitaryCharacter S.G} (hψ : ∀ g, ψ.val g * ψ.val g = 1)
    {R : HC (rowCover A) X} (hr : R.FiniteLength)
    {j : X →ₗ[ℂ] B.V} (hj : HC.ProjectsFinite P.source (operators B) R j)
    {M : HC (ClassicalLift.source S A) X} (hm : HC.Signed P.source χ R M)
    {T : HC (ClassicalLift.target S A) (Z.Full M)} (ht : Z.Realizes M T)
    {U : HC (rowCover S) (Z.Full M)} (hu : HC.Signed P.target ψ T U) :
    U.FiniteLength ∧
    ∃ e : Pol ι ≃ₗ[ℂ] vacuumPart P,
      Z.VacuumMap (Fock.Schrodinger.op P.model.basis) (Analysis.Vacuum.vector P.dim) e ∧
    ∃ l : Z.Full M →ₗ[ℂ] (P.fullObject (χ.twist (operators B))).V,
      HC.ProjectsFinite P.target
        (operators (GoodTower.twist ψ.val (P.fullObject (χ.twist (operators B))))) U l ∧
      ∀ p x, l (Z.q M p x) =
        Analytic.pure P.ω (χ.twist (operators B)) (e p).val (j x) := by
  obtain ⟨ha,hs⟩ := actual_sheets P.dual Z.chart.dual
  obtain ⟨a,s⟩ := ClassicalLift.real_lifts P
  have hM := hm.finite_length (row_classical A).sheets ha.sheets hr
  have hj' := hj.signed hr hχ (row_classical A) ha (row_real A P.source) a hm
  obtain ⟨hT,e,he,l,hl,hp⟩ := Z.history_arrow (h.twist χ) hM hj' ht
  have hl' : HC.ProjectsFinite P.target (operators (P.fullObject (χ.twist (operators B)))) T l := hl
  refine ⟨hu.finite_length hs.sheets (row_classical S).sheets hT,e,he,l,?_,hp⟩
  exact hl'.signed hT hψ hs (row_classical S) s (row_real S P.target) hu

end BMSZ.AC.Model

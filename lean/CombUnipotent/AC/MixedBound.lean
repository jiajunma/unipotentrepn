import CombUnipotent.AC.Arbitrary

/-! # The conditional finite-length statement of Theorem 8.17 on both sheets -/

noncomputable section
namespace BMSZ.AC.Model
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres TensorProduct

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  {xs ys : DualPart}

open Fock
variable {ι : Type} [Fintype ι] [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {L : KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ KGroup (dualCover t) xs}
variable
  [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
  [IsScalarTower ℂ (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)]

variable (Z : Model s t α β b)

open LocalAssumptions

/-- The two annihilator comparisons and finite length are separate
issues. The graded inequality and both cycle assignments have already
been constructed without those inputs. -/
def FullBound (xs : DualPart) : Prop :=
  ClassicalCover s → ClassicalCover t →
  Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature →
  DualPart.RegularDescent xs (finrank ℂ V) → (shape P xs).Nonempty →
    let ys := DualPart.momentDescent xs (finrank ℂ V)
    let D := Mixed.classes s ys
    let E := Mixed.classes (dualCover t) xs
    ∃ L : KGroup s ys →+ KGroup (dualCover t) xs,
      Monotone L ∧ OnGenerators L ∧
      ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC s X), M.FiniteLength →
        M.bounded ys →
        ∃ T : HC t (Z.Full M), Z.Realizes M T ∧ T.FiniteLength ∧ T.bounded xs ∧
          ∀ (F : Layers V X) (hF : Good F M.K),
            (∀ u, F.act u = M.D (HC.direction Q u)) →
            ∀ (U : Layers W (Z.Full M)) (hU : Good U T.K),
              (∀ u, U.act u = T.D (HC.direction P u)) →
              D.valid hF.graded ∧ E.valid hU.graded ∧
              E.value hU.graded ≤ L (D.value hF.graded)

theorem full_bound [FockLength Z]
    [GradedSupport s (DualPart.momentDescent xs (finrank ℂ V))] [GradedSupport t xs] :
    Z.FullBound xs := by
  intro hs ht hv h hx
  obtain ⟨L,⟨hl,hL⟩,_⟩ := Joint.positive_map hs ht (Z.polar h hx) Z.actions
  refine ⟨L,hl,hL,?_⟩
  intro X _ _ M hm hp
  have hy := descent_nonempty Z.chart.dual h hx
  obtain ⟨T,hr,hT⟩ := FockLength.finite (Z := Z) hs ht hv X M hm
  have hb := Z.bounded_of_realizes hs ht hy hx (regular_inclusion Z.chart.dual h hx)
    M hm hp T hr hT
  refine ⟨T,hr,hT,hb,?_⟩
  intro F hF ha U hU hu
  have hd := (GradedSupport.compare (s := s)
    (xs := DualPart.momentDescent xs (finrank ℂ V)) hs hy X M hm F hF ha).mp hp
  obtain ⟨vf,vu,_,le⟩ := Z.arbitrary_upper hs ht hL h hx M T hr hF ha hU hu hd
  exact ⟨vf,vu,le⟩

end BMSZ.AC.Model

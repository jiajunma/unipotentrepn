import CombUnipotent.AC.BundleComparison
import CombUnipotent.AC.BundleLoss
import CombUnipotent.AC.BundleExact
import CombUnipotent.AC.MixedBound

/-! # The comparison of Theorem 8.17 in the groups of algebraic bundles -/

noncomputable section
namespace BMSZ.AC.Bundles
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open Homogeneous hiding Poly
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

theorem arbitrary_upper (hs : ClassicalCover s) (ht : ClassicalCover t) (hL : OnGenerators L)
    (h : DualPart.RegularDescent xs (finrank ℂ V)) (hx : (shape P xs).Nonempty)
    {X : Type} [AddCommGroup X] [Module ℂ X] (M : HC s X)
    (T : HC t (Z.Full M)) (hr : Z.Realizes M T)
    {F : Layers V X} (hF : Good F M.K) (ha : ∀ u, F.act u = M.D (HC.direction Q u))
    {U : Layers W (Z.Full M)} (hU : Good U T.K)
    (hb : ∀ u, U.act u = T.D (HC.direction P u))
    (hp : ∃ n, power F.Gr (sliceIdeal Q (DualPart.momentDescent xs (finrank ℂ V))) n = ⊥) :
    let ys := DualPart.momentDescent xs (finrank ℂ V)
    (Mixed.classes s ys).valid hF.graded ∧ (Mixed.classes (dualCover t) xs).valid hU.graded ∧
      (∃ r, power U.Gr (sliceIdeal P xs) r = ⊥) ∧
      (classOrder (orbitBundles (dualCover t) xs)).le (cycle (dual_classical ht) xs hU.graded)
        (transferComplex hs ht L (cycle hs ys hF.graded)) := by
  obtain ⟨hv,hw,hq,le⟩ := Z.arbitrary_upper hs ht hL h hx M T hr hF ha hU hb hp
  exact ⟨hv,hw,hq,transfer_le hs ht L le⟩

open LocalAssumptions

/-- The order in this assertion uses actual classes inside the complex
Grothendieck group. One geometric map serves for every source and filtration. -/
def FullBound (xs : DualPart) : Prop :=
  ∀ (hs : ClassicalCover s) (ht : ClassicalCover t),
  Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature →
  DualPart.RegularDescent xs (finrank ℂ V) → (shape P xs).Nonempty →
    let ys := DualPart.momentDescent xs (finrank ℂ V)
    ∃ L : GroupOf s ys →ₗ[ℂ] GroupOf (dualCover t) xs, Geometric s t ys xs L hs ht ∧
      ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC s X), M.FiniteLength →
        M.bounded ys →
        ∃ T : HC t (Z.Full M), Z.Realizes M T ∧ T.FiniteLength ∧ T.bounded xs ∧
          ∀ (F : Layers V X) (hF : Good F M.K),
            (∀ u, F.act u = M.D (HC.direction Q u)) →
            ∀ (U : Layers W (Z.Full M)) (hU : Good U T.K),
              (∀ u, U.act u = T.D (HC.direction P u)) →
              (Mixed.classes s ys).valid hF.graded ∧
              (Mixed.classes (dualCover t) xs).valid hU.graded ∧
              cycle hs ys hF.graded ∈ Homogeneous.actual (orbitBundles s ys) ∧
              cycle (dual_classical ht) xs hU.graded ∈
                Homogeneous.actual (orbitBundles (dualCover t) xs) ∧
              (classOrder (orbitBundles (dualCover t) xs)).le
                (cycle (dual_classical ht) xs hU.graded) (L (cycle hs ys hF.graded))

theorem theorem_8_17 [FockLength Z]
    [GradedSupport s (DualPart.momentDescent xs (finrank ℂ V))] [GradedSupport t xs] :
    FullBound Z xs := by
  intro hs ht hv h hx
  obtain ⟨L,hl,hL,up⟩ := Z.full_bound hs ht hv h hx
  refine ⟨_,geometric hs ht L hl hL,?_⟩
  intro X _ _ M hm hp
  obtain ⟨T,hr,hT,hb,bound⟩ := up X M hm hp
  refine ⟨T,hr,hT,hb,?_⟩
  intro F hF ha U hU hu
  obtain ⟨vf,vu,le⟩ := bound F hF ha U hU hu
  exact ⟨vf,vu,cycle_actual hs vf,cycle_actual _ vu,transfer_le hs ht L le⟩

end BMSZ.AC.Bundles

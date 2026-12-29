import CombUnipotent.AC.BundleMap
import CombUnipotent.AC.MixedUpper

/-! # The two effective differences after passage to algebraic bundles -/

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

variable (Z : Model s t α β b) (hs : ClassicalCover s) (ht : ClassicalCover t)
  (c : Polarized P Q xs α β) (hL : OnGenerators L)
  {X : Type} [AddCommGroup X] [Module ℂ X] (M : HC s X)
  {F : Layers V X} (hF : Good F M.K) (ha : ∀ u, F.act u = M.D (HC.direction Q u))
  {r : ℕ}

include c hL

/-- The difference is the sum of the final kernel and all the layer
kernels. Each is an actual class in the target bundle group. -/
theorem graded_loss (hp : power F.Gr (input Q xs) r = ⊥) :
    let A := Z.presentation M ha
    let B := A.raising Z.onto Z.tgt
    let f := A.comparison Z.onto Z.src Z.tgt Z.actions hF
    let ys := DualPart.momentDescent xs (finrank ℂ V)
    let E := Mixed.classes (dualCover t) xs
    let h := dual_classical ht
    let R := Homogeneous.actual (orbitBundles (dualCover t) xs)
    let loss := fun i ↦ extend h xs (layerLoss E b xs (M.compatible hF ha) i)
    ∃ (hT : Good B.layers (Z.K M))
      (he : ∀ k z, f (b.action hF.graded k z) = hT.graded k (f z)),
      Function.Surjective f ∧ (Mixed.classes s ys).valid hF.graded ∧ E.valid hT.graded ∧
      cycle h xs (onKernel f he) ∈ R ∧ (∀ i, loss i ∈ R) ∧
      transferComplex hs ht L (cycle hs ys hF.graded) =
        cycle h xs hT.graded + cycle h xs (onKernel f he) + ∑ i ∈ Finset.range r, loss i := by
  obtain ⟨hT,he,hf,hv,hw,hk,hn,eq⟩ := Z.graded_loss hs ht c hL M hF ha hp
  refine ⟨hT,he,hf,hv,hw,actual_of_nonneg _ hk,fun i ↦ actual_of_nonneg _ (hn i),?_⟩
  dsimp only [cycle]
  rw [transfer_extend,eq,map_add,map_add,map_sum]

end BMSZ.AC.Bundles

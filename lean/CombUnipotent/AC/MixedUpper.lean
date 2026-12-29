import CombUnipotent.AC.Comparison

/-! # The graded comparison and its two kinds of kernels -/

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

variable (Z : Model s t α β b) (hs : ClassicalCover s) (ht : ClassicalCover t)

variable (c : Polarized P Q xs α β) (hL : OnGenerators L)
  {X : Type} [AddCommGroup X] [Module ℂ X] (M : HC s X)
  {F : Layers V X} (hF : Good F M.K) (ha : ∀ u, F.act u = M.D (HC.direction Q u))
  {r : ℕ}

include hs ht c hL

/-- Keep all kernels in both surjections used in the proof of 8.17. -/
theorem graded_loss (hp : power F.Gr (input Q xs) r = ⊥) :
    let A := Z.presentation M ha
    let B := A.raising Z.onto Z.tgt
    let f := A.comparison Z.onto Z.src Z.tgt Z.actions hF
    let D := Mixed.classes s (DualPart.momentDescent xs (finrank ℂ V))
    let E := Mixed.classes (dualCover t) xs
    let loss := layerLoss E b xs (M.compatible hF ha)
    ∃ (hT : Good B.layers (Z.K M))
      (he : ∀ k z, f (b.action hF.graded k z) = hT.graded k (f z)),
      Function.Surjective f ∧ D.valid hF.graded ∧ E.valid hT.graded ∧
      0 ≤ E.value (onKernel f he) ∧ (∀ i, 0 ≤ loss i) ∧
      L (D.value hF.graded) =
        E.value hT.graded + E.value (onKernel f he) + ∑ i ∈ Finset.range r, loss i := by
  have := M.noetherian hF ha
  obtain ⟨hT,hf,he,_⟩ := Z.lift_good M hs.sheets hF ha
  obtain ⟨hv,hw,hn,eq⟩ :=
    Commutative.loss hs ht Z.actions c hL (M.compatible hF ha) (M.regular hF) hp
  obtain ⟨hv',hk,eq'⟩ := exact_value (Mixed.classes (dualCover t) xs) hw _ hf he
  exact ⟨hT,he,hf,hv,hv',hk,hn,eq.trans (congrArg (· + _) eq')⟩

/-- The weighted image filtration works for every good source
filtration, including simultaneous occurrence of the two central characters. -/
theorem graded_upper (hp : power F.Gr (input Q xs) r = ⊥) :
    let B := (Z.presentation M ha).raising Z.onto Z.tgt
    let D := Mixed.classes s (DualPart.momentDescent xs (finrank ℂ V))
    let E := Mixed.classes (dualCover t) xs
    ∃ hT : Good B.layers (Z.K M), D.valid hF.graded ∧ E.valid hT.graded ∧
      (∃ n, power B.layers.Gr (output P xs) n = ⊥) ∧
      E.value hT.graded ≤ L (D.value hF.graded) := by
  obtain ⟨hT,_,_,hv,hw,hk,hn,eq⟩ := Z.graded_loss hs ht c hL M hF ha hp
  refine ⟨hT,hv,hw,((Mixed.domain _ _ _).mp hw).2.1,?_⟩
  rw [eq]
  exact le_trans (le_add_of_nonneg_right hk)
    (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hn i))

end BMSZ.AC.Model

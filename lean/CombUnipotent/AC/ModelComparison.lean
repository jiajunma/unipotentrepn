import CombUnipotent.AC.MixedUpper

/-! # Specialization of the commutative formula to the fixed polynomial model -/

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

variable (hL : OnGenerators L) (h : DualPart.RegularDescent xs (finrank ℂ V))
  (hx : (shape P xs).Nonempty)

include Z hs ht hL h hx

theorem proposition_8_12 : Commutative.OnReduced s t xs b L :=
  Commutative.reduced_slice hs ht Z.actions (Z.polar h hx) hL hx

theorem proposition_8_16 : Commutative.OnBounded s t xs b L :=
  Commutative.bounded_slice hs ht Z.actions (Z.polar h hx) hL hx

theorem graded_slice {X : Type} [AddCommGroup X] [Module ℂ X] (M : HC s X)
    {F : Layers V X} (hF : Good F M.K) (ha : ∀ u, F.act u = M.D (HC.direction Q u))
    {n : ℕ} (hp : power F.Gr (sliceIdeal Q (DualPart.momentDescent xs (finrank ℂ V))) n = ⊥) :
    let B := (Z.presentation M ha).raising Z.onto Z.tgt
    let D := Mixed.classes s (DualPart.momentDescent xs (finrank ℂ V))
    let E := Mixed.classes (dualCover t) xs
    ∃ hT : Good B.layers (Z.K M), D.valid hF.graded ∧ E.valid hT.graded ∧
      (∃ r, power B.layers.Gr (sliceIdeal P xs) r = ⊥) ∧
      E.value hT.graded ≤ L (D.value hF.graded) := by
  dsimp only
  rw [slice_rank hx]
  exact Z.graded_upper hs ht (Z.polar h hx) hL M hF ha (rank_power hp)

end BMSZ.AC.Model

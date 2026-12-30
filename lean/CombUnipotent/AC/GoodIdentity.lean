import CombUnipotent.AC.FullIdentity

/-! # Geometric equality with and without the target annihilator comparison -/

noncomputable section

namespace BMSZ.AC.Model
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  (Z : Model s t α β b)

variable [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
  [IsScalarTower ℂ (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)]

open Homogeneous hiding Poly
open Cycle Cayley.KS Bundles
open scoped Fibres

variable {xs : DualPart} (hs : ClassicalCover s) (ht : ClassicalCover t)
  (hv : Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)
  (h : DualPart.RegularDescent xs (finrank ℂ V)) (he : finrank ℂ V - xs.tail.sum ≤ 1)
  (hx : (shape P xs).Nonempty) {M : HC s X}
  (hb : M.bounded (DualPart.momentDescent xs (finrank ℂ V)))

include hv h he hx hb in
/-- The geometric map can be chosen before choosing the source. The only
bound required here is on the source. -/
theorem full_equality (hm : M.FiniteLength)
    {u : GroupOf s (DualPart.momentDescent xs (finrank ℂ V)) →ₗ[ℂ] GroupOf (dualCover t) xs}
    (hu : Geometric s t (DualPart.momentDescent xs (finrank ℂ V)) xs u hs ht) :
    ∃! T : HC t (Z.Full M), Z.Realizes M T ∧ T.FiniteLength ∧
      ∀ (F : HC.Filtration M) (U : HC.Filtration T), U.Supported xs ∧
        U.targetCycle ht xs = u (cycle hs _ F.good.graded) := by
  obtain ⟨T,hr,hl⟩ := Z.algebraic_length hs ht hv X M hm
  refine ⟨T,⟨hr,hl,?_⟩,fun T' hT ↦ (Z.realization ht hv X M).unique hT.1 hr⟩
  intro F U
  let c := Z.polar h hx
  obtain ⟨L,⟨hl',hL⟩,_⟩ := Joint.positive_map hs ht c Z.actions
  have e := Bundles.unique hs ht (Joint.summand hs ht c) hu (geometric hs ht L hl' hL)
  rw [e]
  exact algebraic_equality Z hs ht hv hL h he hx hb T hr F U

open LocalAssumptions

include hv h he hx in
/-- The class equality and the target annihilator bound required for an
iteration of algebraic lifts. The target comparison is used only in the
second conjunct of the result on the quotient. -/
theorem algebraic_good_equality [DenseOrbit t] :
    let ys := DualPart.momentDescent xs (finrank ℂ V)
    ∃ u : GroupOf s ys →ₗ[ℂ] GroupOf (dualCover t) xs, Geometric s t ys xs u hs ht ∧
      ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC s X), M.FiniteLength → M.bounded ys →
        ∃! T : HC t (Z.Full M), Z.Realizes M T ∧ T.bounded xs ∧ T.FiniteLength ∧
          ∀ (F : HC.Filtration M) (U : HC.Filtration T), U.Supported xs ∧
            U.targetCycle ht xs = u (cycle hs ys F.good.graded) := by
  obtain ⟨u,hu,_⟩ := Bundles.positive_map hs ht (Z.polar h hx) Z.actions
  refine ⟨u,hu,?_⟩
  intro X _ _ M hm hb
  obtain ⟨T,⟨hr,hl,eq⟩,_⟩ := Z.full_equality hs ht hv h he hx hb hm hu
  refine ⟨T,⟨hr,?_,hl,eq⟩,fun T' hT ↦ (Z.realization ht hv X M).unique hT.1 hr⟩
  obtain ⟨U⟩ := HC.filtration_nonempty hl
  obtain ⟨F⟩ := HC.filtration_nonempty hm
  exact (HC.vogan_comparison xs ht hx _ T hl U.levels U.good U.agrees).mpr (eq F U).1

end BMSZ.AC.Model

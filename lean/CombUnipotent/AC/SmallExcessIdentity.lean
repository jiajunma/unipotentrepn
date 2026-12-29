import CombUnipotent.AC.LayerIdentity
import CombUnipotent.AC.GradedTorsion
import CombUnipotent.AC.QuotientLoss

/-! # The two kernel classes for the weighted quotient -/

noncomputable section

namespace BMSZ.AC.Bundles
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

open Cycle Cayley.KS
open Homogeneous hiding Poly
open scoped Fibres

variable {xs : DualPart}
  {L : KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ KGroup (dualCover t) xs}
  (hs : ClassicalCover s) (ht : ClassicalCover t)
  (hv : Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)
  (hL : OnGenerators L)
  (h : DualPart.RegularDescent xs (finrank ℂ V)) (he : finrank ℂ V - xs.tail.sum ≤ 1)
  (hx : (shape P xs).Nonempty) {M : HC s X}
  (hb : M.bounded (DualPart.momentDescent xs (finrank ℂ V)))

include hv hL h he hx hb

/-- Both kernels vanish on the actual orbit. The class identity holds before
complexification with the mixed stabilizer action. -/
theorem small_excess_equality (F : HC.Filtration M) :
    let D := Mixed.classes s (DualPart.momentDescent xs (finrank ℂ V))
    let E := Mixed.classes (dualCover t) xs
    let d := M.compatible F.good F.agrees
    let f := Z.weightedMap F
    D.valid F.good.graded ∧ E.valid (b.action F.good.graded) ∧
      (∀ i, layerLoss E b xs d i = 0) ∧
      E.value (b.action F.good.graded) = L (D.value F.good.graded) ∧
      ∃ (g : Good (Z.imageRaising F).layers (Z.K M))
        (e : ∀ k z, f (b.action F.good.graded k z) = g.graded k (f z)),
        Function.Surjective f ∧ E.valid g.graded ∧ E.value (onKernel f e) = 0 ∧
        E.value g.graded = L (D.value F.good.graded) ∧
        cycle (dual_classical ht) xs g.graded =
          transferComplex hs ht L (cycle hs _ F.good.graded) := by
  have := M.noetherian F.good F.agrees
  let d := M.compatible F.good F.agrees
  let c := Z.polar h hx
  have hr := M.regular F.good
  have hm := Symbols.on_slice F.agrees
  obtain ⟨r,hp⟩ := F.supported_of_bounded hb
  have hp' : power F.levels.Gr (input Q xs) r = ⊥ := rank_power hp
  obtain ⟨hd,hw,eq,ec⟩ := commutative_identity Z d c hs ht he hr hm hp' hL
  obtain ⟨g,hf,e,_⟩ := Z.lift_good M hs.sheets F.good F.agrees
  obtain ⟨hg,hk,hc⟩ := exact_top (dual_classical ht) hw (Z.weightedMap F) hf e
    (Z.graded_kernel_top F hv hs h he hb)
  refine ⟨hd,hw,layer_loss_zero Z d c hs ht he hr hm hp',eq,g,e,hf,hg,hk,?_,hc.symm.trans ec⟩
  have hq := (exact_value (Mixed.classes (dualCover t) xs) hw (Z.weightedMap F) hf e).2.2
  rw [hk,add_zero] at hq
  exact hq.symm.trans eq

include hs ht in
/-- The change of compatible filtration holds already in the integral
Grothendieck group of the target stabilizers. -/
theorem integral_equality (T : HC t (Z.Full M)) (hr : Z.Realizes M T)
    (F : HC.Filtration M) (U : HC.Filtration T) :
    let D := Mixed.classes s (DualPart.momentDescent xs (finrank ℂ V))
    let E := Mixed.classes (dualCover t) xs
    U.Supported xs ∧ E.valid U.good.graded ∧ E.value U.good.graded = L (D.value F.good.graded) := by
  obtain ⟨_,_,_,_,g,_,_,hg,_,eq,_⟩ := small_excess_equality Z hs ht hv hL h he hx hb F
  have hk : (T.K : H → Module.End ℂ (Z.Full M)) = Z.K M := funext hr.1
  have change_action {k k' : H → Module.End ℂ (Z.Full M)} {D : Layers W (Z.Full M)}
      (e : k = k') (a : Good D k) : ∃ a' : Good D k', a.graded = a'.graded := by
    subst k'
    exact ⟨a,rfl⟩
  obtain ⟨a,ha⟩ := change_action hk.symm g
  rw [ha] at hg eq
  obtain ⟨hu,hw,ec⟩ := Commutative.independent_dual ht T a U.good
    (fun u ↦ (hr.2 _).symm) U.agrees ((Mixed.domain _ _ _).mp hg).2.1
  refine ⟨?_,hw,ec.symm.trans eq⟩
  unfold HC.Filtration.Supported
  rwa [slice_rank hx]

theorem algebraic_equality (T : HC t (Z.Full M)) (hr : Z.Realizes M T)
    (F : HC.Filtration M) (U : HC.Filtration T) :
    U.Supported xs ∧ U.targetCycle ht xs =
      transferComplex hs ht L (cycle hs _ F.good.graded) := by
  obtain ⟨hu,_,eq⟩ := integral_equality Z hs ht hv hL h he hx hb T hr F U
  refine ⟨hu,?_⟩
  rw [HC.Filtration.targetCycle,cycle,cycle,transfer_extend,eq]

end BMSZ.AC.Bundles

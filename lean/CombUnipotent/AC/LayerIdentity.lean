import CombUnipotent.AC.PowerSupport
import CombUnipotent.AC.LayerLoss
import CombUnipotent.AC.BundleMap

/-! # Vanishing for all image quotients and the full commutative class -/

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
  {M N : Type} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  [AddCommGroup N] [Module (Poly V) N] [Module ℂ N] [IsScalarTower ℂ (Poly V) N]
  {u : G → M →+ M} {v : G → N →+ N}
  (d : Compatible s u) (e : Compatible s v)
  {xs : DualPart} (c : Polarized P Q xs α β)

open Cycle Cayley.KS Commutative
open Homogeneous hiding Poly
open scoped Fibres
variable {L : KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ KGroup (dualCover t) xs}
  (hs : ClassicalCover s) (ht : ClassicalCover t)
  (he : finrank ℂ V - xs.tail.sum ≤ 1)
  (hr : Rational s (compactOp d))
  (hm : Mixed.OnSlice Q M) {r : ℕ} (hp : power M (input Q xs) r = ⊥)
  [IsNoetherian (Poly V) M]

include Z hs ht c he hr hm hp

/-- The kernel is valid and its class is zero for each index separately. -/
theorem layer_loss_zero (i : ℕ) :
    layerLoss (Mixed.classes (dualCover t) xs) b xs d i = 0 := by
  let D := Mixed.classes s (DualPart.momentDescent xs (finrank ℂ V))
  have hd : D.valid u := Mixed.domain_iff.mpr ⟨inferInstance,⟨_,hp⟩,d,hr⟩
  obtain ⟨L,⟨_,hL⟩,_⟩ := Joint.positive_map hs ht c Z.actions
  let T := preserves d xs
  let w : ThetaQuotient a u (diagonal (Poly V) (Poly W) a u).mkQ := ThetaQuotient.identity
  have hv := (Commutative.reduced hs ht Z.actions c hL (T.action i)
    (Associated.valid_layer hd T i) (layer_killed M (input Q xs) i)).1
  exact (exact_top (dual_classical ht) hv (w.project T i) (w.project_onto T i)
    (TargetMove.project_equivariant (b.action_tmul u) w T i)
    (layer_kernel_top Z d c hs hr he hm hp i)).2.1

theorem commutative_identity (hL : OnGenerators L) :
    let ys := DualPart.momentDescent xs (finrank ℂ V)
    let D := Mixed.classes s ys
    let E := Mixed.classes (dualCover t) xs
    D.valid u ∧ E.valid (b.action u) ∧
      E.value (b.action u) = L (D.value u) ∧
      cycle (dual_classical ht) xs (b.action u) =
        transferComplex hs ht L (cycle hs ys u) := by
  obtain ⟨hd,ht',_,eq⟩ := Commutative.loss hs ht Z.actions c hL d hr hp
  rw [Finset.sum_eq_zero (fun i _ ↦ layer_loss_zero Z d c hs ht he hr hm hp i),add_zero] at eq
  refine ⟨hd,ht',eq.symm,?_⟩
  rw [cycle,cycle,transfer_extend,eq]

end BMSZ.AC.Bundles

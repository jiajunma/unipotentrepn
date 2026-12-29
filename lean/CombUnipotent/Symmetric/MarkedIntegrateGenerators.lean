import CombUnipotent.Symmetric.MarkedIntegrateForm
import CombUnipotent.Symmetric.MarkedIntegrateBases

/-! # Integration equations in a complex Lie algebra identified by the real form -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV BMSZ.Counting.Continuation.Wall

attribute [local instance 100] LieRing.ofAssociativeRing

variable {D : LieData} {A : SmoothGroup} {F : RealFormData A D}
  (S : RealSetting F) (e : D.L ≃ₗ⁅ℂ⁆ S.complex.L)
  (he : ∀ X, e (F.j.map X) = S.identify.map (S.ι.diff X))

include he in
theorem integration_on_generators (M : Fibre D.U) (d : S.complex.L →ₗ[ℂ] End ℂ M.V)
    (h : ∀ X, d (S.identify.map (S.ι.diff X)) = M.d (D.gen (F.j.map X)))
    (Z : S.complex.L) :
    d Z = M.d (D.gen (e.symm Z)) := by
  obtain ⟨X, Y, hs⟩ := real_form_decompose F (e.symm Z)
  have hd := complex_extension_at (d.comp e.toLinearEquiv.toLinearMap)
    (M.d.toLinearMap.comp D.gen) _ _ _ hs
    (real_pullback_generators S e he M d h X) (real_pullback_generators S e he M d h Y)
  change d (e (e.symm Z)) = M.d (D.gen (e.symm Z)) at hd
  rwa [e.apply_symm_apply] at hd

include he in
theorem integrates_iff_generators (M : Fibre D.U) :
    Integrates S M ↔ ∃ δ : Representation ℂ S.C.G M.V,
      ∀ X v (L : Dual ℂ M.V), S.C.Differential X (fun g ↦ L (δ g v))
        (L (M.d (D.gen (e.symm (S.identify.map X))) v)) := by
  constructor
  · rintro ⟨δ, d, hd, hj⟩
    refine ⟨δ, fun X v L ↦ ?_⟩
    rw [← integration_on_generators S e he M d hj]
    exact hd X v L
  · rintro ⟨δ, hd⟩
    refine ⟨δ, (M.d.toLinearMap.comp D.gen).comp e.symm.toLinearEquiv.toLinearMap,
      hd, fun X ↦ ?_⟩
    change M.d (D.gen (e.symm (S.identify.map (S.ι.diff X)))) = _
    rw [real_pullback_inverse S e he]

variable {U : Type} [AddCommGroup U] [Module ℂ U]

def derivedFibre (D : LieData) (r : D.L →ₗ⁅ℂ⁆ End ℂ U) : Fibre D.U where
  V := U
  d := UniversalEnvelopingAlgebra.lift ℂ r

theorem derivedFibre_gen (r : D.L →ₗ⁅ℂ⁆ End ℂ U) (Y : D.L) (v : U) :
    (derivedFibre D r).d (D.gen Y) v = r Y v :=
  DFunLike.congr_fun (enveloping_generator D r Y) v

include he in
theorem derivedFibre_integrates (r : D.L →ₗ⁅ℂ⁆ End ℂ U) (δ : Representation ℂ S.C.G U)
    (hd : ∀ X v (L : Dual ℂ U), S.C.Differential X (fun g ↦ L (δ g v))
      (L (r (e.symm (S.identify.map X)) v))) :
    Integrates S (derivedFibre D r) := by
  apply (integrates_iff_generators S e he _).mpr
  refine ⟨δ, fun X v L ↦ ?_⟩
  exact (congrArg (fun z : U ↦ S.C.Differential X (fun g ↦ L (δ g v)) (L z))
    (derivedFibre_gen (D := D) r (e.symm (S.identify.map X)) v)).mpr (hd X v L)

end BMSZ.Counting.Symmetric.Marked.Cartan

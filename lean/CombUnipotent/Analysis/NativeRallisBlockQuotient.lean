import CombUnipotent.Analysis.NativeRallisBlockPresentation

/-! # Identification of a presented quotient on all completed tensors -/

noncomputable section
namespace BMSZ.Analysis.StarExact
open MeasureTheory Topology QuotientDual

variable {U V : Type*}
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {B : Pairing U V}
variable {G E F X : Type*}
  [MeasurableSpace G] {dg : Measure G}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {A : G → Pairing E F}
  {a : G → U →L[ℂ] U}
variable {D : Type*}
  {s : D → U →L[ℂ] U}
  {t : D → X →L[ℂ] X}

variable {P : Seminorm ℂ (CompletedTensor E U)}
  {Q : Seminorm ℂ (CompletedTensor F V)} {c : ℝ} {B' : G → Pairing U V}

namespace IntegralTests
open CompletedTensor

/-- Recover the actual topological star quotient, with its action on
representatives, from the integral tests of a continuous open map. -/
theorem Presents.quotient_equiv [IsTopologicalAddGroup F] [IsTopologicalAddGroup V]
    (H : Presents dg A B a s t) (I : MatrixIntegral dg A B' P Q c)
    (he : ∀ g u v, B' g u v = B (a g u) v) :
    ∃ e : Star I.form ≃L[ℂ] X, ∀ k z,
      e (I.form.ker.mkQ (map (ContinuousLinearMap.id ℂ E) (s k) z)) =
        t k (e (I.form.ker.mkQ z)) := by
  obtain ⟨p,⟨J⟩,hp⟩ := H
  have hm : Exhausts (ContinuousLinearMap.id ℂ U) B B :=
    ⟨fun _ h v ↦ h v v (fun _ ↦ rfl),fun _ h v ↦ h v v (fun _ ↦ rfl)⟩
  obtain ⟨d,hd,hd'⟩ := inject (matrix I he) J hm (fun _ _ ↦ rfl)
  have h (z) : d (I.form.ker.mkQ z) = p z := by
    have hz := hd' z
    rw [CompletedTensor.map_id] at hz
    exact hz
  have hs : Function.Surjective d := by
    intro x
    obtain ⟨z,rfl⟩ := J.onto x
    exact ⟨_,h z⟩
  let e := LinearEquiv.ofBijective d.toLinearMap ⟨hd,hs⟩
  have hc : Continuous e.symm := by
    apply (J.opened.isQuotientMap p.continuous J.onto).continuous_iff.mpr
    rw [show ⇑p = e ∘ I.form.ker.mkQ from funext fun z ↦ (h z).symm]
    simp only [Function.comp_def,e.symm_apply_apply]
    exact I.form.ker.continuous_mkQ
  refine ⟨⟨e,d.continuous,hc⟩,fun k z ↦ ?_⟩
  change d _ = t k (d _)
  rw [h,h,hp]

end IntegralTests
end BMSZ.Analysis.StarExact

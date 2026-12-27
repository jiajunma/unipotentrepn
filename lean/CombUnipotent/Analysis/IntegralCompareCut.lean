import CombUnipotent.Analysis.IntegralCompareValues

/-! # Restricting an invariant filtration to a subspace -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Layers
open Module
open scoped Classical

variable {V X Y : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]
variable (F : Layers V X) (U : Submodule ℂ X) (hu : ∀ a x, x ∈ U → F.act a x ∈ U)

def cut : Layers V U where
  space n := (F.space n).comap U.subtype
  start := by
    rw [F.start,Submodule.comap_bot,Submodule.ker_subtype]
  mono _ _ e := Submodule.comap_mono (F.mono e)
  act a := (F.act a).restrict (hu a)
  step a n x hx := F.step a n x.val hx
  bracket a b n x hx := F.bracket a b n x.val hx

theorem cut_maps : Maps (F.cut U hu) F U.subtype :=
  ⟨fun _ _ hx ↦ hx,fun _ _ ↦ rfl⟩

theorem cut_injective : Function.Injective (F.cut_maps U hu).induced := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨z,rfl⟩ := (F.cut U hu).lower.mkQ_surjective x
  rw [Maps.induced_mk] at hx
  have h := (Submodule.Quotient.mk_eq_zero _).mp hx
  exact (Submodule.Quotient.mk_eq_zero _).mpr (fun n ↦ h n)

theorem cut_finite [IsNoetherian (Poly V) F.Gr] :
    Module.Finite (Poly V) (F.cut U hu).Gr := by
  have : IsNoetherian (Poly V) (F.cut U hu).Gr :=
    isNoetherian_of_injective (F.cut_maps U hu).induced (F.cut_injective U hu)
  infer_instance

theorem cut_degree (n : ℕ) [FiniteDimensional ℂ (F.space n)] :
    FiniteDimensional ℂ ((F.cut U hu).space n) := by
  let i : (F.cut U hu).space n →ₗ[ℂ] F.space n :=
    (U.subtype.comp ((F.cut U hu).space n).subtype).codRestrict _ (fun x ↦ x.prop)
  exact FiniteDimensional.of_injective i (fun _ _ h ↦ Subtype.ext (Subtype.ext
    (congrArg (fun z : F.space n ↦ z.val) h)))

end BMSZ.Analysis.SectionTen.Moment.Layers

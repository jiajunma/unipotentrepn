import CombUnipotent.Analysis.IntegralCompareGraded
import CombUnipotent.AC.Quotient

/-! # Inverse-image filtration and its strict map into the graded module -/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment
open scoped Classical

variable {V X Y Z : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
  (F : Layers V Y) (j : X →ₗ[ℂ] Y) (a : Coordinate V → Module.End ℂ X)
  (hj : Function.Injective j) (ha : ∀ u x, j (a u x) = F.act u (j x))

def inverse (hj : Function.Injective j)
    (ha : ∀ u x, j (a u x) = F.act u (j x)) : Layers V X where
  space n := (F.space n).comap j
  start := by rw [F.start,Submodule.comap_bot,LinearMap.ker_eq_bot.mpr hj]
  mono _ _ h := Submodule.comap_mono (F.mono h)
  act := a
  step u n x hx := by
    change j (a u x) ∈ F.space (n+1)
    rw [ha]
    exact F.step u n _ hx
  bracket u v n x hx := by
    change j (a u (a v x) - a v (a u x)) ∈ F.space (n+1)
    rw [map_sub,ha,ha,ha,ha]
    exact F.bracket u v n _ hx

theorem inverse_maps : Layers.Maps (inverse F j a hj ha) F j :=
  ⟨fun _ _ hx ↦ hx,ha⟩

theorem inverse_injective : Function.Injective (inverse_maps F j a hj ha).induced := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨z,rfl⟩ := (inverse F j a hj ha).lower.mkQ_surjective x
  rw [Layers.Maps.induced_mk] at hx
  have h := (Submodule.Quotient.mk_eq_zero _).mp hx
  exact (Submodule.Quotient.mk_eq_zero _).mpr (fun n ↦ h n)

theorem inverse_degree (n : ℕ) [FiniteDimensional ℂ (F.space n)] :
    FiniteDimensional ℂ ((inverse F j a hj ha).space n) := by
  let i : (inverse F j a hj ha).space n →ₗ[ℂ] F.space n :=
    (j.comp ((inverse F j a hj ha).space n).subtype).codRestrict _ (fun x ↦ x.prop)
  exact FiniteDimensional.of_injective i (fun _ _ h ↦ Subtype.ext
    (hj (congrArg (fun z : F.space n ↦ z.val) h)))

theorem inverse_finite [IsNoetherian (Poly V) F.Gr] :
    Module.Finite (Poly V) (inverse F j a hj ha).Gr := by
  have : IsNoetherian (Poly V) (inverse F j a hj ha).Gr :=
    isNoetherian_of_injective _ (inverse_injective F j a hj ha)
  infer_instance

end BMSZ.AC.HC

import CombUnipotent.Howe.Grades
import CombUnipotent.Howe.SlotMotion
import CombUnipotent.Howe.HomAction
import CombUnipotent.Analysis.NativeCompactMotion

/-!
# Full compact actions in the normalized Schrödinger pair

Both compact covers act on the original Fock embedding. Their inverse
matrices run through the entire compact isometry groups.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open BMSZ.Analysis.SectionTen.Moment Fock Fock.Schrodinger
open BMSZ.ClassicalSpace BMSZ.Howe Module Symplectic Heisenberg

variable {S A : ClassicalGroup} (P : SchrödingerPair S A) {ι : Type} [Fintype ι]
  {α : (ι → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V)} {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
  (C : Chart S.space A.space α β) {R : Fock.Oscillator S.space A.space β}
  {φ : Pol ι →ₗ[ℂ] Model P.dim}
  (ho : LinearMap.range β = S.space.polarization A.space)
  (hφi : Function.Injective φ) (h1 : φ 1 = Vacuum.vector P.dim)
  (hφ : ∀ w p, φ (R.op w p) = op P.model.basis w (φ p))

include C ho hφi h1 hφ

theorem source_motion :
    Nonempty (CompactMotion β φ (A.space.postHowe S.V) P.compactSource) := by
  obtain ⟨χ, r, _, he, q, hq, heq⟩ :=
    P.compact_source (LinearMap.ker_eq_bot.mpr C.injective) ho hφi h1 hφ
  let κ := fun k : A.native.K ↦
    (howeAction ((1 : S.V ≃ₗ[ℂ] S.V), (A.native.defining.data.rep k.val).val⁻¹)).toLinearMap
  refine ⟨χ, κ, ?_, r, he, q, hq, heq⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨k, rfl⟩
    exact ⟨⟨_, A.space.compactGroup.inv_mem
      (show (A.native.defining.data.rep k.val).val ∈ A.space.compactGroup from k.prop)⟩, rfl⟩
  rintro _ ⟨g, rfl⟩
  obtain ⟨k, hk⟩ := inverse_covers (A := A) g g.prop
  exact ⟨k, by dsimp only [κ]; rw [hk]; rfl⟩

theorem target_motion :
    Nonempty (CompactMotion β φ (S.space.preHowe A.V) P.compactTarget) := by
  obtain ⟨χ, r, _, he, q, hq, heq⟩ :=
    P.compact_target (LinearMap.ker_eq_bot.mpr C.injective) ho hφi h1 hφ
  let κ := fun k : S.native.K ↦
    (howeAction ((S.native.defining.data.rep k.val).val⁻¹, (1 : A.V ≃ₗ[ℂ] A.V))).toLinearMap
  refine ⟨χ, κ, ?_, r, he, q, hq, heq⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨k, rfl⟩
    exact ⟨⟨_, S.space.compactGroup.inv_mem
      (show (S.native.defining.data.rep k.val).val ∈ S.space.compactGroup from k.prop)⟩, rfl⟩
  rintro _ ⟨g, rfl⟩
  obtain ⟨k, hk⟩ := inverse_covers (A := S) g g.prop
  exact ⟨k, by dsimp only [κ]; rw [hk]; rfl⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

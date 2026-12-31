import CombUnipotent.Analysis.IntegralMarkOrbitFrame

/-! # Every Y i vanishes, so the conjugated sum vanishes -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    (Y : ∀ i, End ℂ (A.row i)) (δ : Bool)

/-- Every Y i vanishes, so the conjugated sum vanishes. -/
theorem pencil_fibre_closed (hy : ∀ i, Y i ≠ 0 ↔ i.val = 0 ∧ δ = true) (hd : δ = false) :
    H.e.conj (sumMap Y) = 0 := by
  have hY : ∀ i, Y i = 0 := by
    intro i
    by_contra hne
    obtain ⟨_, hδ⟩ := (hy i).mp hne
    exact Bool.noConfusion (hδ.symm.trans hd)
  have hsum : sumMap Y = 0 := by
    apply LinearMap.ext
    intro v
    change (fun i => (Y i) (v i)) = (fun _ => 0)
    funext i
    simp [hY i]
  rw [hsum]
  exact map_zero H.e.conj

end BMSZ.Theory.LeviExtension.Effective

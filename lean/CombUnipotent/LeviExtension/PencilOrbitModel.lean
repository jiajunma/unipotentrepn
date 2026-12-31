import CombUnipotent.LeviExtension.PencilOrbitAmbient
import CombUnipotent.LeviExtension.PencilOrbitSpan
import CombUnipotent.LeviExtension.WittMiddle

/-! # The zero pencil line gives a linear equivalence onto the middle -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Jordan ClassicalSpace
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] {J : End ℂ V}
    (F : ((U × U) × W) ≃ₗ[ℂ] V) (D : End ℂ U) (R : End ℂ W)
    (l : V ≃ₗ[ℂ] V) (N : End ℂ W) {X : End ℂ V}

/-- The zero pencil line gives a linear equivalence onto the middle. -/
theorem pencil_orbit_model (he : l.conj J = grading hE) (hj : ∀ a b w, J (F ((a,b),w)) = F ((a,-b),0)) : ∃ r : W ≃ₗ[ℂ] ↥(middle Q E), ∀ w : W, (r w : V) = l (F ((0,0),w)) := by
  let s : W →ₗ[ℂ] ((U × U) × W) :=
    { toFun := fun w => ((0, 0), w)
      map_add' := by
        intro x y
        simp
      map_smul' := by
        intro c x
        simp }
  let φ : W →ₗ[ℂ] V := l.toLinearMap.comp (F.toLinearMap.comp s)
  have hφ (w : W) : φ w = l (F ((0, 0), w)) := rfl
  have hmem : ∀ w : W, φ w ∈ middle Q E := by
    intro w
    rw [hφ w]
    exact pencil_orbit_ambient (hE := hE) (F := F) (l := l)
      (he := he) (hj := hj) (w := w)
  let g : W →ₗ[ℂ] ↥(middle Q E) := φ.codRestrict (middle Q E) hmem
  have hg (w : W) : (g w : V) = l (F ((0, 0), w)) := by
    change φ w = l (F ((0, 0), w))
    exact hφ w
  have hginj : Function.Injective g := by
    intro w w' hww
    have h : l (F ((0, 0), w)) = l (F ((0, 0), w')) := by
      rw [← hg w, ← hg w', hww]
    have hF := F.injective (l.injective h)
    exact congrArg (fun p : (U × U) × W => p.2) hF
  have hgsurj : Function.Surjective g := by
    intro z
    obtain ⟨w, hw⟩ :=
      pencil_orbit_span (hE := hE) (F := F) (l := l)
        (he := he) (hj := hj) (x := z)
    refine ⟨w, Subtype.ext ?_⟩
    rw [hg w]
    exact hw
  refine ⟨LinearEquiv.ofBijective g ⟨hginj, hgsurj⟩, ?_⟩
  intro w
  change (g w : V) = l (F ((0, 0), w))
  exact hg w

end BMSZ.Theory.LeviExtension.Effective

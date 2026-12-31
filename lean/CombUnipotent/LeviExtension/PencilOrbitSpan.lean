import CombUnipotent.LeviExtension.PencilOrbitCenter
import CombUnipotent.LeviExtension.WittMiddle

/-! # Every middle-space vector lies in the required pencil image -/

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

/-- Every middle-space vector lies in the required pencil image. -/
theorem pencil_orbit_span (he : l.conj J = grading hE)
    (hj : ∀ a b w, J (F ((a, b), w)) = F ((a, -b), 0)) :
    ∀ x : middle Q E, ∃ w : W, l (F ((0, 0), w)) = (x : V) := by
  intro x
  have hgrad : grading hE (x : V) = 0 :=
    grading_middle hE x.property
  let y : V := l.symm (x : V)
  have hy : l y = (x : V) := l.apply_symm_apply (x : V)
  let p : (U × U) × W := F.symm y
  let a : U := p.1.1
  let b : U := p.1.2
  let w : W := p.2
  have hp : p = ((a, b), w) := by
    rfl
  have hFp : F p = y := F.apply_symm_apply y
  have harg : l (F ((a, b), w)) = (x : V) := by
    calc
      l (F ((a, b), w)) = l (F p) := by rw [hp]
      _ = l y := by rw [hFp]
      _ = (x : V) := hy
  have hcenter :=
    pencil_orbit_center (hE := hE) (F := F) (l := l) he hj a b w
  have hzero : l (F ((a, -b), 0)) = 0 := by
    rw [← hcenter, harg]
    exact hgrad
  have hFzero : F ((a, -b), 0) = 0 := by
    apply l.injective
    simpa using hzero
  have hpair : ((a, -b), (0 : W)) = (0 : (U × U) × W) := by
    apply F.injective
    rw [map_zero]
    exact hFzero
  have ha : a = 0 := by
    simpa using congrArg (fun z : (U × U) × W => z.1.1) hpair
  have hnegb : -b = 0 := by
    simpa using congrArg (fun z : (U × U) × W => z.1.2) hpair
  have hb : b = 0 := neg_eq_zero.mp hnegb
  have hp' : p = ((0, 0), w) := by
    calc
      p = ((a, b), w) := hp
      _ = ((0, 0), w) := by rw [ha, hb]
  have hyF : y = F ((0, 0), w) := by
    calc
      y = F p := hFp.symm
      _ = F ((0, 0), w) :=
        congrArg (fun q : (U × U) × W => F q) hp'
  refine ⟨w, ?_⟩
  calc
    l (F ((0, 0), w)) = l y :=
      congrArg (fun v : V => l v) hyF.symm
    _ = (x : V) := hy

end BMSZ.Theory.LeviExtension.Effective

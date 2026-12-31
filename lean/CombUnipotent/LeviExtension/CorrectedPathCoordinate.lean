import CombUnipotent.Orbit.Eigenflag.SeriesPoint
import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.EffectiveScalar

/-! # A separating family of dual readings makes d injective -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {X Y S R T : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R] [CommRing T] [Algebra ℂ T]
    (u : S →ₐ[ℂ] R) (v : R →ₐ[ℂ] T) (D : S ⊗[ℂ] X)
variable [FiniteDimensional ℂ X] {Λ : Type} (U : Submodule ℂ X)
    (d : Λ → S ⊗[ℂ] ↥U) (Z : Λ → R ⊗[ℂ] X) (x : X)

/-- A separating family of dual readings makes d injective. -/
theorem corrected_path_coordinate {X S : Type} [AddCommGroup X] [Module ℂ X] [CommRing S] [Algebra ℂ S] [FiniteDimensional ℂ X] {Λ : Type} (U : Submodule ℂ X) (d : Λ → S ⊗[ℂ] ↥U) (hd : ∀ i j, i ≠ j → ∃ l : Dual ℂ ↥U, read l (d i) ≠ read l (d j)) : Function.Injective d := by
  intro i j h
  by_contra hne
  obtain ⟨l, hl⟩ := hd i j hne
  exact hl (congrArg (fun t => read l t) h)

end BMSZ.Theory.LeviExtension.Effective

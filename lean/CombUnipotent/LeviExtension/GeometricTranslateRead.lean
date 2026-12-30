import CombUnipotent.LeviExtension.GeometricReadAct
import CombUnipotent.LeviExtension.GeometricTranslateAct
import CombUnipotent.LeviExtension.EffectiveWitt

/-! # Reading after transport composes the coordinate functional with R g -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment

variable {V G S : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    [CommRing S] [Algebra ℂ S] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)

/-- Reading after transport composes the coordinate functional with R g. -/
theorem geometric_translate_read (φ : Poly (middle Q E) →ₐ[ℂ] S) (c : S) (g k : G) (l : Coordinate V) :
  read l (wittSymbol hE s φ c (g * k)) =
    read (l.comp ((s.rep g).conj.toLinearMap)) (wittSymbol hE s φ c k) := by
  dsimp only [wittSymbol, symbol]
  rw [geometric_translate_act s g k, geometric_read_act s g l]

end BMSZ.Theory.LeviExtension.CompactBase

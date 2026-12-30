import CombUnipotent.LeviExtension.EffectivePunctured
import CombUnipotent.LeviExtension.WittPunctured
import CombUnipotent.LeviExtension.EffectiveWitt

/-! # Conjugation preserves the membership needed to apply hl -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC LaurentPolynomial
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)

/-- Conjugation preserves the membership needed to apply hl. -/
theorem witt_cartan_middle (U : Submodule ℂ (End ℂ V)) (hU : Q.p ≤ U) (l : Coordinate V)
    (hl : ∀ x : ↥U, l (x : End ℂ V) = 0) (g : G)
    (y : End ℂ (middle Q E)) (hy : y ∈ hE.adapted.space.p) :
    l ((s.rep g).conj (middleLift hE y)) = 0 := by
  have hx : (s.rep g).conj (middleLift hE y) ∈ U :=
    hU (Q.conj_mem_p (s.compact g) (middle_cartan hE y hy))
  exact hl ⟨(s.rep g).conj (middleLift hE y), hx⟩

end BMSZ.Theory.LeviExtension.Effective

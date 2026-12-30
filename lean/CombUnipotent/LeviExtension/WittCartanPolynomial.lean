import CombUnipotent.LeviExtension.WittCartanMiddle
import CombUnipotent.LeviExtension.WittCartanVariable
import CombUnipotent.LeviExtension.EffectivePunctured
import CombUnipotent.LeviExtension.WittPunctured
import CombUnipotent.LeviExtension.EffectiveWitt

/-! # The specified coordinate polynomial vanishes on the adapted p-part -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC LaurentPolynomial
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)

/-- The specified coordinate polynomial vanishes on the adapted p-part. -/
theorem witt_cartan_polynomial (U : Submodule ℂ (End ℂ V)) (hU : Q.p ≤ U) (l : Coordinate V)
    (hl : ∀ x : ↥U, l (x : End ℂ V) = 0) (g : G) :
    ∀ y ∈ hE.adapted.space.p,
      MvPolynomial.eval (fun a ↦ a y)
        (MvPolynomial.X ((l.comp (s.rep g).conj.toLinearMap).comp (middleLift hE)) :
          Poly (middle Q E)) = 0 := by
  intro y hy
  have ht : middleLift hE y ∈ Q.p := middle_cartan hE y hy
  have hmem : (s.rep g).conj (middleLift hE y) ∈ U :=
    hU (Q.conj_mem_p (s.compact g) ht)
  calc
    MvPolynomial.eval (fun a ↦ a y)
        (MvPolynomial.X ((l.comp (s.rep g).conj.toLinearMap).comp (middleLift hE)) :
          Poly (middle Q E)) =
        l ((s.rep g).conj (middleLift hE y)) := by
      simpa only [ev] using
        (witt_cartan_variable (hE := hE) (s := s) l g y)
    _ = 0 := by
      exact hl ⟨(s.rep g).conj (middleLift hE y), hmem⟩

end BMSZ.Theory.LeviExtension.Effective

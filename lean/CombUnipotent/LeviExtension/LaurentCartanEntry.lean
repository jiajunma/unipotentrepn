import CombUnipotent.LeviExtension.WittCartanSupport
import CombUnipotent.LeviExtension.WittCartanGrading
import CombUnipotent.LeviExtension.WittCartanZero
import CombUnipotent.LeviExtension.EffectivePunctured
import CombUnipotent.LeviExtension.WittPunctured
import CombUnipotent.LeviExtension.EffectiveWitt

/-! # The Laurent symbol vanishes under the stated coordinate hypotheses -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC LaurentPolynomial
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    (N : Type) [AddCommGroup N] [Module (Poly (middle Q E)) N]

/-- The Laurent symbol vanishes under the stated coordinate hypotheses. -/
theorem laurent_cartan_entry
    (hx : Mixed.OnSlice hE.adapted.space N)
    (U : Submodule ℂ (End ℂ V))
    (hU : Q.p ≤ U)
    (l : Coordinate V)
    (hl : ∀ x : ↥U, l (x : End ℂ V) = 0)
    (g : G) :
    read l (laurentSymbol hE s N g) = 0 := by
  have h := witt_entry hE s (extension (Poly (middle Q E)) N)
    (witt_cartan_zero hE N hx) (T 1) l g
  have hgrad : l ((s.rep g).conj (grading hE)) = 0 :=
    witt_cartan_grading (hE := hE) (s := s) U hU l hl g
  have hsupp : extension (Poly (middle Q E)) N
      (MvPolynomial.X ((l.comp (s.rep g).conj.toLinearMap).comp (middleLift hE)) :
        Poly (middle Q E)) = 0 :=
    witt_cartan_support (hE := hE) (s := s) (N := N) hx U hU l hl g
  simpa [laurentSymbol, hgrad, hsupp] using h

end BMSZ.Theory.LeviExtension.Effective

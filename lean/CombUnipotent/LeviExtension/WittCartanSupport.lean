import CombUnipotent.LeviExtension.WittCartanPolynomial
import CombUnipotent.LeviExtension.EffectivePunctured
import CombUnipotent.LeviExtension.WittPunctured
import CombUnipotent.LeviExtension.EffectiveWitt

/-! # The slice polynomial vanishes on the slice and annihilates the module -/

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

/-- The slice polynomial vanishes on the slice and annihilates the module. -/
theorem witt_cartan_support (hx : Mixed.OnSlice hE.adapted.space N)
    (U : Submodule ℂ (End ℂ V)) (hU : Q.p ≤ U) (l : Coordinate V)
    (hl : ∀ x : ↥U, l (x : End ℂ V) = 0) (g : G) :
    extension (Poly (middle Q E)) N
      (MvPolynomial.X ((l.comp (s.rep g).conj.toLinearMap).comp (middleLift hE)) :
        Poly (middle Q E)) = 0 := by
  have hp : ∀ y ∈ hE.adapted.space.p,
      MvPolynomial.eval (fun a ↦ a y)
        (MvPolynomial.X ((l.comp (s.rep g).conj.toLinearMap).comp (middleLift hE)) :
          Poly (middle Q E)) = 0 := by
    intro y hy
    have ht : middleLift hE y ∈ Q.p := middle_cartan hE y hy
    have htU : (s.rep g).conj (middleLift hE y) ∈ U :=
      hU (Q.conj_mem_p (s.compact g) ht)
    have hzero := hl ⟨(s.rep g).conj (middleLift hE y), htU⟩
    simpa using hzero
  have hAnn : (MvPolynomial.X ((l.comp (s.rep g).conj.toLinearMap).comp (middleLift hE)) :
      Poly (middle Q E)) ∈ Module.annihilator (Poly (middle Q E)) N := hx _ hp
  exact extension_zero (Poly (middle Q E)) N _ hAnn

end BMSZ.Theory.LeviExtension.Effective

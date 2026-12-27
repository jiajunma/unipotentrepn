import CombUnipotent.Analysis.PrincipalWittWall
import CombUnipotent.Analysis.SpFourHCBound

/-! # Sharpness for the concrete flag integral on the rank-two target -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model
open Heisenberg MvPolynomial

def SpFour.geometry : RadialPolynomial.Geometry SpFour.coord (Fin 2) where
  exp := SpFour.a
  incl := LinearMap.id
  radial := SpFour.coord_idem
  square := ∑ i : Fin 2, (X i)^2
  trace z := by rw [SpFour.radial_sq]; simp

theorem SpFour.reaches (t : ℝ) (ht : 1 ≤ t) : ∃ g, SpFour.coord g = Principal.wall t :=
  ⟨SpFour.a (Principal.wall t),SpFour.coord_a (t := Principal.wall t) ⟨zero_le_one.trans ht,le_rfl⟩⟩

namespace Witt.Three

def Split.geometry : RadialPolynomial.Geometry Split.coord (Fin 2) where
  exp := Multiplicative.ofAdd
  incl := LinearMap.id
  radial _ := rfl
  square := ∑ i : Fin 2, (X i)^2
  trace z := by simp [Split.coord]

variable {H : Type*} [Group H] [TopologicalSpace H] {T : H → Coord 2}
  {A : Oscillator (H × G) 24} {α : Type*}

theorem flag_paper (d : RadialPolynomial.Geometry T α) {E U : Type*}
    [AddCommGroup E] [AddCommGroup U] [Module ℂ E] [Module ℂ U]
    [TopologicalSpace E] [TopologicalSpace U]
    {i : E →L[ℂ] C(K,ℂ)} {j : U →L[ℂ] C(K,ℂ)}
    (h : ExponentAt T A SpFour.xi i j) : PaperAt T A SpFour.xi d i j := by
  obtain ⟨p,q,c,I,hc',hI⟩ := h
  exact ⟨p,q,c,I,hc',(QuotientDual.sharp_iff _ I d SpFour.xi_positive).mpr hI⟩

theorem restricted_sharp :
    continuousPicture.exponents Split.coord Split.osc SpFour.xi :=
  Split.sharp_wall SpFour.xi_lower SpFour.xi_upper

theorem restricted_sharp_paper :
    continuousPicture.paper Split.coord Split.osc SpFour.xi Split.geometry :=
  flag_paper Split.geometry restricted_sharp

variable {J : Type*} [TopologicalSpace J] [CompactSpace J]
  {W : Oscillator (SpFour.G × G) 24}
  (D : Oscillator.CartanFrames J W 2 0 2 (SpFour.coord ∘ Prod.fst) (cartan.coord ∘ Prod.snd))
  (hv : ∀ p : SpFour.G × G, Vacuum.CartanValue 2 0 2
      (SpFour.coord p.1) (cartan.coord p.2) 1 (W.vacuum p))

include D hv

theorem full_exponent {E U : Type*}
    [AddCommGroup E] [AddCommGroup U] [Module ℂ E] [Module ℂ U]
    [TopologicalSpace E] [TopologicalSpace U]
    (i : E →L[ℂ] C(K,ℂ)) (j : U →L[ℂ] C(K,ℂ))
    (hi : ∃ x, i x = 1) (hj : ∃ y, j y = 1) : ExponentAt SpFour.coord W SpFour.xi i j :=
  exact_wall SpFour.xi_lower SpFour.xi_upper SpFour.coord SpFour.coord_one SpFour.reaches
    D hv i j hi hj

theorem full_picture (Z : Realization) : Z.exponents SpFour.coord W SpFour.xi :=
  full_exponent D hv Z.i Z.i Z.admits Z.admits

theorem full_sharp : continuousPicture.exponents SpFour.coord W SpFour.xi :=
  full_picture D hv continuousPicture

theorem full_sharp_paper : continuousPicture.paper SpFour.coord W SpFour.xi SpFour.geometry :=
  flag_paper SpFour.geometry (full_sharp D hv)

end Witt.Three
end BMSZ.Analysis.Principal.Model

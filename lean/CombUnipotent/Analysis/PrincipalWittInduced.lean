import CombUnipotent.Analysis.PrincipalWittSharp

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt.Three
open Real MeasureTheory Heisenberg
open BMSZ.Analysis.Principal.Model.Frame (sections one_mem)

structure Realization where
  E : Type
  [add : AddCommGroup E]
  [action : Module ℂ E]
  [top : TopologicalSpace E]
  i : E →L[ℂ] C(K,ℂ)
  admits : ∃ x, i x = 1

attribute [instance] Realization.add Realization.action Realization.top

def continuousPicture : Realization where
  E := sections M
  i := incl
  admits := has_const

universe uH uE uU uA
variable {H : Type uH} {J : Type*} [Group H] [TopologicalSpace H] [TopologicalSpace J] [CompactSpace J]
  {Ξ : Coord 2 → ℝ} (hΞ : HC (2/2) 4 7 Ξ)
  (T : H → Coord 2) (he : T 1 = 0) (ht : ∀ t : ℝ, 1 ≤ t → ∃ g, T g = wall t)
  {W : Oscillator (H × G) 24}
  (D : Oscillator.CartanFrames J W 2 0 2 (T ∘ Prod.fst) (cartan.coord ∘ Prod.snd))
  (hv : Vacuum.Spherical W.vacuum)



def Realization.exponents (Z : Realization) (T : H → Coord 2) (W : Oscillator (H × G) 24)
    (Ξ : Coord 2 → ℝ) := ExponentAt T W Ξ (E := Z.E) (U := Z.E) Z.i Z.i

def Realization.paper (Z : Realization) (T : H → Coord 2) (W : Oscillator (H × G) 24)
    (Ξ : Coord 2 → ℝ) {α : Type uA} (d : RadialPolynomial.Geometry T α) :=
  PaperAt T W Ξ d (E := Z.E) (U := Z.E) Z.i Z.i

include hΞ he ht D hv

theorem Realization.sharp (Z : Realization) :
    Z.exponents T W Ξ :=
  exact_exponent (E := Z.E) (U := Z.E) hΞ T he ht D hv Z.i Z.i Z.admits Z.admits

theorem Realization.sharp_paper (Z : Realization) {α : Type uA} (d : RadialPolynomial.Geometry T α) :
    Z.paper T W Ξ d :=
  exact_exponent_paper (E := Z.E) (U := Z.E) hΞ T he ht D hv Z.i Z.i Z.admits Z.admits d

theorem sharp : continuousPicture.exponents T W Ξ :=
  Realization.sharp hΞ T he ht D hv continuousPicture

theorem sharp_paper {α : Type uA} (d : RadialPolynomial.Geometry T α) :
    continuousPicture.paper T W Ξ d :=
  Realization.sharp_paper hΞ T he ht D hv continuousPicture d

end BMSZ.Analysis.Principal.Model.Witt.Three

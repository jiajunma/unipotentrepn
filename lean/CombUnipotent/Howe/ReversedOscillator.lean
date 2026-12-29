import CombUnipotent.Howe.ReversedFrame
import CombUnipotent.Analysis.SymplecticNormalization
import CombUnipotent.Analysis.SymplecticRestriction

/-!
# Reversal of a normalized oscillator

Conjugating the swapped action implements the momentum reflection on
both sides of Heisenberg covariance. The character on the compact product
is inverted, as required by the two exponents of the vacuum formula.
-/

noncomputable section
namespace BMSZ.Analysis
open Heisenberg RootDensity
open scoped InnerProductSpace

variable {l : ℕ} {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

namespace Heisenberg.Oscillator
variable (B : Oscillator (G × H) l)

def reversed : Oscillator (H × G) l where
  atPoint g := ((Symplectic.swap B).atPoint g).conjugate
  one u := by
    change bar (B.atPoint 1 |>.op (bar u)) = u
    rw [B.one,bar_bar]
  mul g h u := by
    change bar ((B.atPoint (g.swap * h.swap)).op (bar u)) =
      bar ((B.atPoint g.swap).op (bar (bar ((B.atPoint h.swap).op (bar u)))))
    rw [B.mul,bar_bar]
  strong u := bar.continuous.comp ((Symplectic.swap B).strong (bar u))

theorem reversed_op (g : G) (h : H) (u : Model l) :
    (B.reversed.atPoint (h,g)).op u = bar ((B.atPoint (g,h)).op (bar u)) := rfl

end Heisenberg.Oscillator

namespace Symplectic
variable {S T : Signature} {t : G → Coord S.rank} {r : H → Coord T.rank}
  {A : Defining S t} {X : Defining T r} {B : Oscillator (G × H) l}

def DualPair.reversed (D : DualPair A X B) : DualPair X A B.reversed where
  howe := D.howe.symm
  basis := D.basis.reversed
  implements g x s := by
    change Implementer.flipP l ((B.atPoint g.swap).sym (Implementer.flipP l (point x s))) = _
    rw [reflected_point,D.implements,reflected_point,neg_neg,D.basis.reversed_action]
    rfl

namespace Two
variable {a : CompactLine A} {b : CompactLine X}

omit [TopologicalSpace G] [TopologicalSpace H] in
theorem zeta_exchange (a : CompactLine A) (b : CompactLine X) (g : G) (h : H) :
    zeta b a h g = (zeta a b g h)⁻¹ := by
  rw [zeta,zeta,zpow_neg,zpow_neg,mul_inv_rev,inv_inv]

theorem Normalized.reversed (e : Normalized B a b) : Normalized B.reversed b a := by
  intro h hh g hg
  have he := (B.atPoint (g,h)).iso (Vacuum.vector l) (Vacuum.vector l)
  rw [e g hg h hh,pairing_wave,map_smul,inner_smul_left,inner_smul_right,← pairing_wave,
    Heisenberg.unit,mul_one] at he
  have hi : (zeta a b g h)⁻¹ = star (zeta a b g h) := inv_eq_of_mul_eq_one_left he
  rw [Oscillator.reversed_op,bar_vector,e g hg h hh,bar_smul,bar_vector,zeta_exchange a b g h,hi]

end Two
end Symplectic
end BMSZ.Analysis

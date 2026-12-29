import CombUnipotent.Symmetric.MarkedOrientation
import CombUnipotent.Symmetric.MarkedCharts

/-! # The unique imaginary sign and its pullback in Counting (4.6) -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Equiv MulAction OAI.Saxl
open scoped Classical

variable {n : ℕ} (x : Marked n) (u : Bool) (o : S n)

theorem imSign_rule : x.SignRule u o (x.bare.imSign u) where
  quadratic := x.bare.imSign_sq u
  sign := x.imaginary_sign u
  trivial g := x.chamber_sign o g u

theorem imSign_eq (χ : x.bare.stab →* ℂ) (h : x.SignRule u o χ) :
    χ = x.bare.imSign u := by
  apply MonoidHom.ext
  intro g
  obtain ⟨b, a, hb, ha, rfl⟩ := x.imaginary_factor o g u
  rw [map_mul, h.trivial b hb, h.sign a ha, map_mul, x.chamber_sign o b u hb,
    x.imaginary_sign u a ha]

theorem imSign_unique : ∃! χ : x.bare.stab →* ℂ, x.SignRule u o χ :=
  ⟨_, x.imSign_rule u o, x.imSign_eq u o⟩

theorem marked_sign (χ : x.bare.stab →* ℂ) (h : x.SignRule u o χ) (k : x.stab) :
    χ (Subgroup.inclusion x.stab_le k) = x.imSign u k := by
  rw [x.imSign_eq u o χ h, x.sign_restrict]

/-- Transport to another representative and pull back the imaginary character
for any ordering there. This is the conjugation appearing in (4.6). -/
theorem cross_sign {y : Marked n} {g : S n} (hm : y = g • x) (χ : y.bare.stab →* ℂ)
    (h : y.SignRule u o χ) (k : x.stab) :
    χ (Subgroup.inclusion y.stab_le (stabilizerEquivStabilizer hm k)) = x.imSign u k :=
  (y.marked_sign u o χ h _).trans (sign_transport hm k u)

theorem induced_sign {A : Inducer n} (d : x.Realizes u A)
    {y : Marked n} {g : S n} (hm : y = g • x) (χ : y.bare.stab →* ℂ)
    (h : y.SignRule u o χ) (k : A.K) :
    χ (Subgroup.inclusion y.stab_le (stabilizerEquivStabilizer hm (d.equiv k))) = A.χ k :=
  (x.cross_sign u o hm χ h _).trans (d.equiv_sign k)

end BMSZ.Counting.Symmetric.Marked

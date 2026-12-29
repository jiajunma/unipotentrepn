import CombUnipotent.Analysis.IntegralGoodRank

/-! # Linear maps on fibres and ideal powers -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.StarExact Analysis.QuotientDual
open Module Orbit Orbit.SYD Moment
open scoped Classical

variable {R E F : Type*} [CommRing R] [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F]

/-- Reduce a module map modulo an ideal. -/
def fibre_map (f : E →ₗ[R] F) (I : Ideal R) :
    (E ⧸ multiple E I) →ₗ[R] (F ⧸ multiple F I) :=
  Submodule.mapQ _ _ f (by
    rw [← Submodule.map_le_iff_le_comap, multiple, multiple, Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top)

theorem fibre_map_mk (f : E →ₗ[R] F) (I : Ideal R) (x : E) :
    fibre_map f I ((multiple E I).mkQ x) = (multiple F I).mkQ (f x) := rfl

/-- Any linear map over the polynomial ring preserves all ideal powers. -/
def power_restriction (f : E →ₗ[R] F) (I : Ideal R) (n : ℕ) :
    power E I n →ₗ[R] power F I n :=
  f.restrict (p := power E I n) (q := power F I n) (by
    change power E I n ≤ (power F I n).comap f
    rw [← Submodule.map_le_iff_le_comap, power, power, Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top)

theorem power_composite (f : E →ₗ[R] F) (g : F →ₗ[R] E) (c : R)
    (h : ∀ x, g (f x) = c • x) (I : Ideal R) (n : ℕ) (x : power E I n) :
    power_restriction g I n (power_restriction f I n x) = c • x :=
  Subtype.ext (h x.val)

end BMSZ.Theory.LeviExtension

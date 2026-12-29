import CombUnipotent.AC.ReesInvariantRadical
import CombUnipotent.AC.SliceSupport
import CombUnipotent.Analysis.IntegralCycleFamilyNilCharacteristic

/-! # A separated admissible slice module is supported on the nilpotent cone
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open Analysis.SectionTen.HarishChandra
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {Q : ClassicalSpace V} {s : Cover G Q}
    {M : Type} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
    [IsScalarTower ℂ (Poly V) M] {v : G → M →+ M}
    (d : Compatible s v) (h : Mixed.OnSlice Q M)
variable [FiniteDimensional ℂ V] [IsNoetherian (Poly V) M]
    (hr : Rational s (compactOp d)) (ht : FiniteTypes (Affine.rep d))
    (hs : ∀ x : M, (∀ n, x ∈ power M (point (0 : End ℂ V)).asIdeal n) → x = 0)

include h hr ht hs in
theorem nilpotent_support {x : End ℂ V} (hx : x ∈ Symbols.support Q M) :
    x ^ finrank ℂ V = 0 := by
  apply Stabilizer.FamilyBounds.NilSupport.nilpotent
  intro p hp hi
  obtain ⟨n,hn⟩ := invariant_radical d h hr ht hs p hp hi
  have he := hx.2 _ hn
  rw [map_pow] at he
  exact IsNilpotent.eq_zero ⟨n,he⟩

end BMSZ.AC.Rees

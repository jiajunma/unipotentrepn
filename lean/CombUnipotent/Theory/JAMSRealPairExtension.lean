import CombUnipotent.Theory.JAMSRealPairLaws

/-! # Complex linearity, the Lie bracket and uniqueness of extension -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem pair_extension_add {R : Type} [LieRing R] {L : Type} [LieRing L] [LieAlgebra ℂ L] {M :
    Type} [LieRing M] [LieAlgebra ℂ M] (i : R →+ L) (d : R →+ M) (hi : Function.Bijective
    (pairExpansion i)) (z w : L) :
    pairExtension i d hi (z+w) = pairExtension i d hi z + pairExtension i d hi w := by
  rcases hi.surjective z with ⟨⟨x, y⟩, hxy⟩
  rcases hi.surjective w with ⟨⟨u, v⟩, huv⟩
  rw [← hxy, ← huv, pair_expansion_add i x y u v]
  rw [pair_extension_eval i d hi (x + u) (y + v),
    pair_extension_eval i d hi x y,
    pair_extension_eval i d hi u v]
  exact (pair_expansion_add d x y u v).symm

theorem pair_extension_smul {R : Type} [LieRing R] [LieAlgebra ℝ R] {L : Type} [LieRing L]
    [LieAlgebra ℂ L] {M : Type} [LieRing M] [LieAlgebra ℂ M] (i : R →+ L) (d : R →+ M) (hi :
    Function.Bijective (pairExpansion i)) (his : ∀ (a : ℝ) (x : R), i (a • x) = (a : ℂ) • i x) (hds
    : ∀ (a : ℝ) (x : R), d (a • x) = (a : ℂ) • d x) (a : ℂ) (z : L) :
    pairExtension i d hi (a • z) = a • pairExtension i d hi z := by
  obtain ⟨p, hp⟩ := hi.surjective z
  rcases p with ⟨x, y⟩
  rw [← hp]
  rw [pair_expansion_smul i his a x y]
  rw [pair_extension_eval i d hi (a.re • x - a.im • y) (a.im • x + a.re • y)]
  rw [pair_extension_eval i d hi x y]
  exact (pair_expansion_smul d hds a x y).symm

theorem pair_extension_lie {R : Type} [LieRing R] {L : Type} [LieRing L] [LieAlgebra ℂ L] {M :
    Type} [LieRing M] [LieAlgebra ℂ M] (i : R →+ L) (d : R →+ M) (hi : Function.Bijective
    (pairExpansion i)) (hib : ∀ x y : R, i ⁅x,y⁆ = ⁅i x,i y⁆) (hdb : ∀ x y : R, d ⁅x,y⁆ = ⁅d x,d
    y⁆) (z w : L) :
    pairExtension i d hi ⁅z,w⁆ = ⁅pairExtension i d hi z,pairExtension i d hi w⁆ := by
  obtain ⟨⟨x, y⟩, hz⟩ := hi.surjective z
  obtain ⟨⟨u, v⟩, hw⟩ := hi.surjective w
  rw [← hz, ← hw]
  rw [pair_expansion_lie i hib x y u v]
  rw [pair_extension_eval i d hi (⁅x, u⁆ - ⁅y, v⁆) (⁅x, v⁆ + ⁅y, u⁆)]
  rw [pair_extension_eval i d hi x y, pair_extension_eval i d hi u v]
  exact (pair_expansion_lie d hdb x y u v).symm

theorem pair_extension_unique {R : Type} [LieRing R] {L : Type} [LieRing L] [LieAlgebra ℂ L] {M :
    Type} [LieRing M] [LieAlgebra ℂ M] (i : R →+ L) (d : R →+ M) (hi : Function.Bijective
    (pairExpansion i)) (g : L →ₗ⁅ℂ⁆ M) (h : ∀ x, g (i x) = d x) (z : L) :
    g z = pairExtension i d hi z := by
  obtain ⟨⟨x, y⟩, hz⟩ := hi.surjective z
  subst z
  rw [pair_extension_eval i d hi x y]
  simp only [pairExpansion, map_add, map_smul, h]

end BMSZ.Theory.Paper.JAMS.Family

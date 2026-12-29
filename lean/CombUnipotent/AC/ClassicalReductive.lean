import CombUnipotent.AC.NaturalAction

/-! # Reductivity in the form required by the primitive orbit theorem -/

noncomputable section
namespace BMSZ.AC.ClassicalOrbit
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical

open Analysis.SectionTen.Moment Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
  [FiniteDimensional ℂ V]

theorem of_irreducible (h : LieModule.IsIrreducible ℂ (matrixLie Q) V) :
    CentralRadical Q := by
  have : LieModule.IsFaithful ℂ (matrixLie Q) V :=
    ⟨fun _ _ he ↦ Subtype.ext he⟩
  exact (LieAlgebra.hasCentralRadical_and_of_isIrreducible_of_isFaithful
    ℂ (matrixLie Q) V).1.radical_eq_center

theorem of_commuting (h : ∀ x y : matrixLie Q, ⁅x,y⁆ = 0) : CentralRadical Q := by
  change LieAlgebra.radical ℂ (matrixLie Q) = LieAlgebra.center ℂ (matrixLie Q)
  refine le_antisymm (fun x _ ↦ (LieModule.mem_maxTrivSubmodule ℂ _ _ x).mpr ?_)
    (LieAlgebra.center_le_radical _ _)
  exact fun y ↦ h y x

theorem small_orthogonal (he : Q.ε = 1) (hd : finrank ℂ V ≤ 2) : CentralRadical Q := by
  let b := finBasis ℂ V
  apply of_commuting
  intro x y
  let a := LieAlgebra.ad ℂ (matrixLie Q) x
  have h : a.ker = ⊤ := by
    apply Growth.basis_test b
    intro i j
    rw [LinearMap.mem_ker]
    by_cases hij : i = j
    · rw [hij,Growth.self_zero he,map_zero]
    have ht : ∀ k, k = i ∨ k = j := by
      intro k
      by_contra! h
      have hik := Fin.val_ne_of_ne hij
      have hi := Fin.val_ne_of_ne h.1
      have hj := Fin.val_ne_of_ne h.2
      omega
    change ⁅x,Growth.elementary Q (b i) (b j)⁆ = 0
    rw [← lie_skew,Growth.central b he ht,neg_zero]
  exact LinearMap.mem_ker.mp (show y ∈ a.ker from h.ge Submodule.mem_top)

/-- Issue 204. Includes the zero Lie algebra and the orthogonal plane. -/
theorem reductive (Q : ClassicalSpace V) : CentralRadical Q := by
  rcases subsingleton_or_nontrivial V with h|h
  · apply of_commuting
    intro x y
    apply Subtype.ext
    apply LinearMap.ext
    exact fun _ ↦ Subsingleton.elim _ _
  rcases Q.ε_cases with he|he
  · rcases le_or_gt (finrank ℂ V) 2 with hd|hd
    · exact small_orthogonal he hd
    exact of_irreducible (irreducible_large hd Q)
  exact of_irreducible (irreducible_alternating he)

end BMSZ.AC.ClassicalOrbit

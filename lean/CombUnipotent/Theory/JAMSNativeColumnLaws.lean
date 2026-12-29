import CombUnipotent.Theory.JAMSNativeColumns

/-! # The matrix inclusion of the real tangent preserves its Lie structure -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Theory.GoodOscillator BMSZ.Analysis.Polar.Lie
open scoped ComplexConjugate Matrix.Norms.Operator
open BMSZ.Orbit BMSZ.Analysis.OpenCell.Compact

theorem native_column_smul {s : Signature} {b : BasisAt s} (hb : Adapted b) (r : ℝ) (x : realLie
    (standardGroup_cover s)) :
    nativeColumn hb (r • x) = (r : ℂ) • nativeColumn hb x := by
  apply Subtype.ext
  change columnCoordinates b (nativeOperator (standardGroup_cover s) (r • x)) =
    (r : ℂ) • columnCoordinates b (nativeOperator (standardGroup_cover s) x)
  rw [nativeOperator_smul]
  rw [← IsScalarTower.algebraMap_smul ℂ r (nativeOperator (standardGroup_cover s) x)]
  rw [map_smul] <;> rfl

theorem native_column_lie {s : Signature} {b : BasisAt s} (hb : Adapted b) (x y : realLie
    (standardGroup_cover s)) :
    nativeColumn hb ⁅x,y⁆ = ⁅nativeColumn hb x,nativeColumn hb y⁆ := by
  apply Subtype.ext
  change columnCoordinates b (nativeOperator (standardGroup_cover s) ⁅x, y⁆) =
    ⁅columnCoordinates b (nativeOperator (standardGroup_cover s) x),
      columnCoordinates b (nativeOperator (standardGroup_cover s) y)⁆
  rw [nativeOperator_lie]
  simp only [LieRing.of_associative_ring_bracket, map_sub, map_mul]

theorem native_column_pair {s : Signature} {b : BasisAt s} (hb : Adapted b) :
    Function.Bijective (pairExpansion (nativeColumn hb)) := by
  let a := standardGroup_cover s
  have hval (x y : realLie a) :
      (pairExpansion (nativeColumn hb) (x, y)).val =
        columnCoordinates b (nativeOperator a x + Complex.I • nativeOperator a y) := by
    change columnCoordinates b (nativeOperator a x) +
        Complex.I • columnCoordinates b (nativeOperator a y) = _
    rw [map_add, map_smul]
  constructor
  · intro p q hpq
    rcases p with ⟨x, y⟩
    rcases q with ⟨u, w⟩
    have hv := congrArg Subtype.val hpq
    rw [hval x y, hval u w] at hv
    have hop := (columnCoordinates b).injective hv
    obtain ⟨hx, hy⟩ := native_parts_unique a hop
    cases hx
    cases hy
    rfl
  · intro Z
    let A := (columnCoordinates b).symm Z.val
    have hA : columnCoordinates b A = Z.val := by
      exact (columnCoordinates b).apply_symm_apply Z.val
    have hA_mem : A ∈ (standardGroup s).space.g := by
      apply (coordinates_mem_lie hb A).mp
      rw [hA]
      exact Z.2
    obtain ⟨x, y, hxy⟩ := native_parts_exists a hA_mem
    refine ⟨(x, y), ?_⟩
    apply Subtype.ext
    rw [hval x y, hxy]
    exact hA

end BMSZ.Theory.Paper.JAMS.Family

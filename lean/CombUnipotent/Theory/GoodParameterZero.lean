import CombUnipotent.Theory.GoodParameterCharts

/-! # The genuine character of the metaplectic group at rank zero -/

noncomputable section

namespace BMSZ.Theory.GoodParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower
open GoodCoinvariant Analysis.SectionTen.Moment.Cycle.Stabilizer
open FamilyBounds

variable {S : Stage} (d : S.toClassicalGroup.CoverData) (hd : S.sig.dim = 0)

include hd in
theorem kernel (g : S.G) : S.native.cover.proj g = 1 := by
  have : Subsingleton S.V := Module.finrank_zero_iff.mp (S.dimension_eq.trans hd)
  apply S.matrix.rep.injective
  apply Subtype.ext
  ext
  exact Subsingleton.elim _ _

include hd in
theorem matrix (g : S.G) : S.native.defining.data.rep g = 1 := by
  change S.matrix.rep (S.native.cover.proj g) = _
  rw [kernel hd,map_one]
  rfl

include hd in
theorem compact (g : S.G) : g ∈ S.native.K := by
  change (S.native.defining.data.rep g).val ∈ S.space.compactGroup
  rw [matrix hd]
  exact S.space.compactGroup.one_mem

include hd d in
theorem finite : Finite S.G :=
  Set.finite_univ_iff.mp (d.finite.subset (fun g _ ↦ kernel hd g))

variable (hm : S.sig.kind = .M)
include hd hm d

theorem square (g : S.G) : d.standard.line.value g * d.standard.line.value g = 1 := by
  rw [← pow_two,d.standard.line.square hm g (compact hd g),Two.gradeDet_kernel (matrix hd g)]

def genuine : UnitaryCharacter S.G where
  val := {
    toFun := d.standard.line.value
    map_one' := d.standard.line.one
    map_mul' := fun g h ↦ d.standard.line.mul g (compact hd g) h (compact hd h) }
  cont := by
    have := finite d hd
    exact continuous_of_discreteTopology
  unit g := by
    change ‖d.standard.line.value g‖ = 1
    rcases mul_self_eq_one_iff.mp (square d hd hm g) with e|e <;> simp [e]

theorem sign (g : S.G) (h : g ≠ 1) : (genuine d hd hm).val g = -1 := by
  rcases mul_self_eq_one_iff.mp (square d hd hm g) with e|e
  · exact (h (d.standard.line.genuine hm g (matrix hd g) e)).elim
  exact e

end BMSZ.Theory.GoodParameter

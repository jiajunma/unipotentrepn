import CombUnipotent.Theory.SectionOther

/-! # Strict restriction sequence for parabolics in the determinant kernel -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.QuotientDual Analysis.OpenCell Filter Topology
open InducedUnitary MeasureTheory

namespace SmoothInduction
variable {G H M L : Type} [Group G] [Group H] [Group M] [Group L]
variable [TopologicalSpace G] [TopologicalSpace H] {i : H →* G}
    {δ : G →* ℂ}
    {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K} {A : Decomposition Q dk}
    {X : Action M} {Y : Action G} {S : Sections A X Y}
    {K' : Subgroup H} [MeasurableSpace K'] {dk' : Measure K'}
    {A' : Decomposition (Q.comap i) dk'} {X' : Action L} {Y' : Action H}
    {S' : Sections A' X' Y'}

variable {c : Fibre S S'} {k : Kernel i δ}

namespace OrbitMaps
open Langlands (pull)
open UnitaryLift (ShortExact)
variable (o : OrbitMaps c k) {t : G}

theorem off (ht : δ t = -1) (v : Y'.V) :
    o.T (o.extendOther t v) = 0 := by
  rw [o.zero_iff]
  intro x
  change S.realize (Y.act t⁻¹ (o.E v)) (i x) = _
  rw [S.translate,o.write]
  apply c.away
  rw [map_mul,k.even,one_mul,map_inv,ht]
  norm_num

theorem fill (ht : δ t = -1) {v : Y.V} (h : o.T v = 0) :
    o.extendOther t (o.atOther t v) = v := by
  apply same S
  intro a
  change S.realize (Y.act t⁻¹ (o.E (o.T (Y.act t v)))) a = S.realize v a
  rw [S.translate,o.write]
  rcases k.split ht a with ⟨x,rfl⟩|⟨x,rfl⟩
  · rw [(o.zero_iff v).mp h]
    apply c.away
    rw [map_mul,k.even,one_mul,map_inv,ht]
    norm_num
  · rw [mul_inv_cancel_right,c.here,o.read,S.translate,c.e.symm_apply_apply]

def exact (ht : δ t = -1) (a : CompleteModel Y) (b : CompleteModel Y') :
    ShortExact (pull (k.conjugate t) Y') (pull i Y) Y' where
  i := o.extendOther t
  q := o.T
  inc := o.insert t
  proj := o.proj
  closed := (o.left_other t).isClosedEmbedding (o.atOther t).continuous
    (o.extendOther t).continuous
  openMap := a.openMap b o.T (fun v ↦ ⟨o.E v,o.left v⟩)
  onto := fun v ↦ ⟨o.E v,o.left v⟩
  exactness := by
    ext v
    change o.T v = 0 ↔ ∃ y, o.extendOther t y = v
    exact ⟨fun h ↦ ⟨_,o.fill ht h⟩,by rintro ⟨y,rfl⟩; exact o.off ht y⟩

end OrbitMaps
end SmoothInduction

end BMSZ.Theory

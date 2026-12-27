import CombUnipotent.Theory.SectionZero

/-! # Split restriction maps on the first open orbit -/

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

structure OrbitMaps (c : Fibre S S') (k : Kernel i δ) where
  T : Y.V →L[ℂ] Y'.V
  E : Y'.V →L[ℂ] Y.V
  read : ∀ v x, S'.realize (T v) x = c.e (S.realize v (i x))
  write : ∀ v a, S.realize (E v) a = c.localMap k a v

theorem Fibre.maps [IsTopologicalGroup G] [IsTopologicalGroup H]
    (c : Fibre S S') (k : Kernel i δ) (m : Full S (lines G)) (n : Full S' (lines H))
    (p : ∀ q : Q, δ q.val = 1) : Nonempty (OrbitMaps c k) := by
  obtain ⟨T,hT⟩ := c.restrict m n k.directions
  obtain ⟨E,hE⟩ := c.extension k m n p
  exact ⟨T,E,hT,hE⟩

namespace OrbitMaps
variable (o : OrbitMaps c k)

theorem left (v : Y'.V) : o.T (o.E v) = v := by
  apply same S'
  intro x
  rw [o.read,o.write,c.here,c.e.apply_symm_apply]

theorem proj (x : H) (v : Y.V) : o.T (Y.act (i x) v) = Y'.act x (o.T v) := by
  apply same S'
  intro a
  rw [o.read,S.translate,S'.translate,o.read,map_mul i]

theorem sec (x : H) (v : Y'.V) : o.E (Y'.act x v) = Y.act (i x) (o.E v) := by
  apply same S
  intro a
  rw [o.write,S.translate,o.write]
  by_cases h : δ a = 1
  · obtain ⟨b,rfl⟩ := (k.range a).mp h
    rw [← map_mul i,c.here,c.here,S'.translate]
  rw [c.away k h,c.away k (by rwa [map_mul,k.even,mul_one])]

theorem zero_iff (v : Y.V) :
    o.T v = 0 ↔ ∀ x : H, S.realize v (i x) = 0 := by
  constructor
  · intro h x
    apply c.e.injective
    rw [← o.read,h,map_zero,map_zero]
    rfl
  · intro h
    apply same S'
    intro x
    rw [o.read,h,map_zero,map_zero]
    rfl

end OrbitMaps
end SmoothInduction

end BMSZ.Theory

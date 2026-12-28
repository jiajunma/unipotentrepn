import CombUnipotent.Theory.ParabolicTraceModel

/-! # A finite separated kernel follows from compact admissibility -/

noncomputable section

namespace BMSZ.Theory.CharacterSpace.Parabolic
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology
open scoped Classical

variable {M G : Type} [Group M] [Group G]
  [TopologicalSpace M]
  [MeasurableSpace M]
  [TopologicalSpace G]
  [MeasurableSpace G]
  {p : Parabolic M G}

open Column
namespace Normalized
variable {c : Chart p} {X : Action M} {Y : Action G} (v : Normalized c X Y)
variable [IsTopologicalGroup G] [T2Space G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
variable [PolynormableSpace ℂ X.V] [FirstCountableTopology X.V] [SeparatingDual ℂ X.V]
  (hc : @CompleteSpace X.V (IsTopologicalAddGroup.rightUniformSpace _))
  {f : p.target.test} (hf : Continuous f.val) (hs : HasCompactSupport f.val)
include hc hf hs

theorem finite (ha : Admissible p.K Y) (hl : LeftSmooth f.val) (hb : Bifinite p.K f.val) :
    ∃ D : FiniteSeries p.K X.V Y.V, ∀ k t x L, v.kernel f k t x L =
      ∑ i, D.b i t * D.d i x * L (v.ev k.val (D.v i)) := by
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  have := c.haarP
  have he (y z : Y.V) (h : ∀ g, v.ev g y = v.ev g z) : y = z := by
    exact sub_eq_zero.mp (v.detects _ fun g ↦ by rw [map_sub,h,sub_self])
  have h (t : p.K) (x : X.V) : ∃ y : Y.V, ∀ g,
      Frechet.Represents c.dp (vector v.W f.val t.val x g) (v.ev g y) := by
    obtain ⟨φ,r⟩ := exists_vector c.closed v.strong hf hs c.dp t.val x
    obtain ⟨y,e⟩ := v.full φ (transform c.dp r) (smooth c.closed v.strong hs c.dp r hl)
    exact ⟨y,fun g ↦ (e g).symm ▸ r g⟩
  choose T hT using h
  obtain ⟨D,e⟩ := separated (ρ := Y) (T := T) v.ev v.right he hT
    c.closed v.strong hf hs ha hb
  refine ⟨D,fun k t x L ↦ ?_⟩
  have hr : L (v.ev k.val (T t x)) = v.kernel f k t x L := by
    simpa only [kernel,Column.vector,Column.entry,map_smul,smul_eq_mul] using (hT t x k.val L).2
  rw [← hr,e]
  simp only [map_sum,map_smul,smul_eq_mul]

end Normalized

end BMSZ.Theory.CharacterSpace.Parabolic

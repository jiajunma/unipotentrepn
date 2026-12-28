import CombUnipotent.Theory.WavefrontColumnCharacter
import CombUnipotent.Theory.WavefrontColumnSmooth

/-! # Haar charts for arbitrary normalized parabolic character comparisons -/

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

/-- The registered measures are on the subgroups with their Borel structures. -/
structure Measures (p : Parabolic M G) where
  dm : Measure M
  dg : Measure G
  dk : Measure p.K
  dn : Measure p.N
  measurableK : p.measK = Subtype.instMeasurableSpace
  measurableN : p.measN = Subtype.instMeasurableSpace
  sameK : HEq p.dk dk
  sameN : HEq p.dn dn
  [haarM : dm.IsHaarMeasure]
  [haarG : dg.IsHaarMeasure]
  [haarK : dk.IsHaarMeasure]
  [right : dk.IsMulRightInvariant]
  [haarN : dn.IsHaarMeasure]

attribute [instance] Measures.haarM Measures.haarG Measures.haarK Measures.right Measures.haarN

theorem same_integral {X : Type} {a b : MeasurableSpace X}
    {μ : @Measure X a} {ν : @Measure X b} (e : a = b) (h : HEq μ ν) (f : X → ℂ) :
    (∫ x, f x ∂μ) = ∫ x, f x ∂ν := by
  cases e
  rw [eq_of_heq h]

def test (p : Parabolic M G) (f : G → ℂ) (l : M) (k : p.K) (n : p.N) :=
  f (k.val⁻¹ * p.embed l * n.val * k.val)

theorem Measures.constant (m : Measures p) (f : p.target.test) (l : M) :
    (p.constantTerm f).val l =
      (Real.sqrt (p.modulus l) : ℂ) * ∫ k, ∫ n, test p f.val l k n ∂m.dn ∂m.dk := by
  rw [p.integral]
  congr 1
  refine (same_integral m.measurableK m.sameK _).trans ?_
  apply integral_congr_ae
  exact Eventually.of_forall fun k ↦ same_integral m.measurableN m.sameN _

/-- The parabolic is parametrized by the actual Levi and radical.
The two Haar formulas contain no representation-theoretic assertion. -/
structure Chart (p : Parabolic M G) extends Measures p where
  P : Subgroup G
  closed : IsClosed (P : Set G)
  radical : IsClosed (p.N : Set G)
  compact : CompactSpace p.K
  cover : ∀ g : G, ∃ (a : P) (k : p.K), a.val * k.val = g
  embed : Continuous p.embed
  modular : Continuous p.modulus
  proper : IsProperMap (fun z : M × p.N ↦ p.embed z.1 * z.2.val)
  inside : ∀ (m : M) (n : p.N), p.embed m * n.val ∈ P
  dp : Measure P
  [haarP : dp.IsHaarMeasure]
  split : ∀ F : P → ℂ, Continuous F → HasCompactSupport F →
    (∫ a, F a ∂dp) =
      ∫ m, ∫ n, F ⟨p.embed m * n.val,inside m n⟩ ∂dn ∂dm
  decompose : ∀ F : G → ℂ, Continuous F → HasCompactSupport F →
    (∫ g, F g ∂dg) = ∫ k, ∫ a : P, F (a.val * k.val) ∂dp ∂dk

attribute [instance] Chart.haarP

end BMSZ.Theory.CharacterSpace.Parabolic

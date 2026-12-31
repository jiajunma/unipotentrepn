import CombUnipotent.Theory.InductionTwoOrbits

/-! # Transport the obstruction back to the actual matrix conjugacy classes -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Orbit.SYD

namespace Langlands.RankOne
open RealClasses

variable {D : LocalData} [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)] {J : ParabolicModel} {e : J.Levi}

theorem encode_card {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {xs : DualPart} (m : OrbitCycle C xs) :
    (encode m).support.card = m.support.card := by
  change (Finsupp.mapDomain label m).support.card = _
  rw [Finsupp.mapDomain_support_of_injective RealClasses.injective,
    Finset.card_image_of_injective _ RealClasses.injective]

theorem wf (reg : J ∈ D.parabolics)
    (bounded : J.restriction e ∈ J.source.bounded)
    (zero : J.xs = [])
    (unit : encode (J.source.wf (J.restriction e)) = basis [])
    (small : (J.s = .M ∧ Module.finrank ℂ J.P = 1) ∨
      (J.s = .Dstar ∧ Module.finrank ℂ J.P = 2)) :
    (J.target.wf (J.normalized e)).support.card = 2 := by
  have hk : 0 < Module.finrank ℂ J.P := by rcases small with h|h <;> rw [h.2] <;> decide
  have hc : second J.xs ≤ Module.finrank ℂ J.P := by rw [zero];exact Nat.zero_le _
  obtain ⟨_,hf,_⟩ := J.hp.geometric_unique J.hs hk hc
  obtain ⟨_,hb⟩ := (ParabolicModel.comparisons reg).2 _ bounded
  rw [← encode_card, hb _ hf, (J.hp.geometric_rule_iff J.hs hk hc).mp hf,
    J.hp.encode_map J.hs hk hc,unit]
  rcases small with u|u
  · rw [u.1,u.2,two_M]
  rw [u.1,u.2,two_Dstar]

end Langlands.RankOne

end BMSZ.Theory

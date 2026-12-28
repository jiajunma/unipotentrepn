import CombUnipotent.Theory.ParabolicTraceDecompose

/-! # Absolute integrability before exchanging the Levi and compact variables -/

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

namespace Normalized
variable {c : Chart p} {X : Action M} {Y : Action G} (v : Normalized c X Y)
variable [IsTopologicalGroup G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [BorelSpace M] [SecondCountableTopology M]
  [LocallyCompactSpace M] [IsTopologicalGroup M]
  {f : p.target.test} (hf : Continuous f.val) (hs : HasCompactSupport f.val)
include hf hs

theorem source_integral (x : X.V) (L : X.V →L[ℂ] ℂ) :
    (∫ l, (p.constantTerm f).val l * L (X.act l x) ∂c.dm) =
      ∫ k : p.K, v.kernel f k k x L ∂c.dk := by
  let _ := c.compact
  let _ := c.toMeasures.haarN
  let _ := c.toMeasures.haarM
  let _ := c.toMeasures.haarK
  let : LocallyCompactSpace p.N := c.radical.locallyCompactSpace
  let : SecondCountableTopology p.N := inferInstanceAs (SecondCountableTopology (p.N : Set G))
  let : SecondCountableTopology p.K := inferInstanceAs (SecondCountableTopology (p.K : Set G))
  let a (l : M) := (Real.sqrt (p.modulus l) : ℂ) * L (X.act l x)
  have ha : Continuous a := c.weight.mul (L.continuous.comp (v.orbit x))
  let F (z : (M × p.K) × p.N) := test p f.val z.1.1 z.1.2 z.2 * a z.1.1
  have he := c.embed
  have hc : Continuous F := by unfold F test; fun_prop
  have hi : Integrable F ((c.dm.prod c.dk).prod c.dn) := by
    obtain ⟨S,N,hS,hN,h⟩ := c.support hs.isCompact
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact ((hS.prod isCompact_univ).prod hN)
    rintro ⟨⟨l,k⟩,n⟩ hn
    have e := h k k l n (subset_tsupport f.val (left_ne_zero_of_mul hn))
    exact ⟨⟨e.1,Set.mem_univ _⟩,e.2⟩
  let A (l : M) (k : p.K) := ∫ n, F ((l,k),n) ∂c.dn
  have hA : Integrable (Function.uncurry A) (c.dm.prod c.dk) := hi.integral_prod_left
  refine Eq.trans ?_ ((integral_integral_swap hA).trans ?_)
  · apply integral_congr_ae
    refine Eventually.of_forall fun l ↦ ?_
    simp only [A,F,a,c.toMeasures.constant,integral_mul_const]
    ring
  apply integral_congr_ae
  exact Eventually.of_forall fun k ↦ (v.split_kernel hf hs k k x L).symm

end Normalized

end BMSZ.Theory.CharacterSpace.Parabolic

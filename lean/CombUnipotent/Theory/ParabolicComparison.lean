import CombUnipotent.Theory.ParabolicCycles

/-! # Proposition 9.5 on a fixed parabolic, with the external inputs separated -/

noncomputable section

namespace BMSZ.Theory
open Module Orbit ClassicalSpace Analysis SYD Moment.Signed Cayley.KS
open scoped Classical

namespace ParabolicModel

variable (J : ParabolicModel) (hsv : J.SchmidVilonen) (hb : J.Barbasch)
  (hk : 0 < finrank ℂ J.P) (hc : second J.xs ≤ finrank ℂ J.P)
  {e f : J.Levi}
include hsv hb hk hc

theorem weak_induction (he : J.restriction e ∈ J.source.bounded) :
    J.normalized e ∈ J.target.bounded ∧
    J.target.weak (J.normalized e) =
      induce J.hp J.hs J.xs (J.source.weak (J.restriction e)) := by
  obtain ⟨ht,hw⟩ := hb e he
  obtain ⟨F,hF,_⟩ := J.hp.geometric_unique J.hs hk hc
  refine ⟨ht,?_⟩
  rw [← J.source.compare _ hsv.1 he,← J.target.compare _ hsv.2 ht,hw F hF,
    geometric_induce J.hp J.hs hk hc F hF]

/-- The diagram equality in the journal statement of Proposition 9.5. -/
theorem eq_938 (he : J.restriction e ∈ J.source.bounded) :
    J.normalized e ∈ J.target.bounded ∧
    diagrams J.hs (J.target.weak (J.normalized e)) =
      inductionMap J.s (finrank ℂ J.P)
        (diagrams (J.hp.adapted.row J.hs) (J.source.weak (J.restriction e))) := by
  obtain ⟨ht,hw⟩ := J.weak_induction hsv hb hk hc he
  exact ⟨ht,by rw [hw,diagrams_induce J.hp J.hs hk hc]⟩

/-- The equality test needs only weak cycles. This conclusion does not
assert that either bundle classes or representations are recovered. -/
theorem weak_eq_iff (he : J.restriction e ∈ J.source.bounded)
    (hf : J.restriction f ∈ J.source.bounded) :
    J.target.weak (J.normalized e) = J.target.weak (J.normalized f) ↔
      J.source.weak (J.restriction e) = J.source.weak (J.restriction f) := by
  rw [(J.weak_induction hsv hb hk hc he).2,(J.weak_induction hsv hb hk hc hf).2,
    (induce_injective J.hp J.hs hk hc).eq_iff]

end ParabolicModel

end BMSZ.Theory

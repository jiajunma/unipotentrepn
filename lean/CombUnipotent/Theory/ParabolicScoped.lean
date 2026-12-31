import CombUnipotent.LocalData

/-! # Proposition 9.5 for the local models and its specialization to the marked algorithm -/

noncomputable section

namespace BMSZ.Theory
open Module Orbit ClassicalSpace Analysis SYD Moment.Signed Cayley.KS
open scoped Classical

namespace ParabolicModel
variable {D : LocalData} [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)] {J : ParabolicModel}
  (h : J ∈ D.parabolics) (hk : 0 < finrank ℂ J.P) (hc : second J.xs ≤ finrank ℂ J.P)
  {e : J.Levi} (he : J.restriction e ∈ J.source.bounded)

include h hk hc he

theorem prop_9_5 :
    J.normalized e ∈ J.target.bounded ∧
    diagrams J.hs (J.target.weak (J.normalized e)) =
      inductionMap J.s (finrank ℂ J.P)
        (diagrams (J.hp.adapted.row J.hs) (J.source.weak (J.restriction e))) :=
  J.eq_938 (comparisons h).1 (comparisons h).2 hk hc he

/-- A marked expression for the source associated class suffices. The
target class need not be a sum of lines in the chosen presentation. -/
theorem marked_source {β : Type*}
    (L : Lines (J.hp.adapted.row J.hs) J.source.B β) (m : β →₀ ℤ)
    (hm : J.source.ac (J.restriction e) = L.realized m) :
    diagrams J.hs (J.target.weak (J.normalized e)) =
      inductionMap J.s (finrank ℂ J.P) (MYD.forget (L.marked m)) := by
  rw [(prop_9_5 h hk hc he).2,CycleData.weak,hm,L.forget_apply]

end ParabolicModel

end BMSZ.Theory

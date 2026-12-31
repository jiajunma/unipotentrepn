import CombUnipotent.Analysis.IntegralCycleReflectionTwists
import CombUnipotent.Theory.ParabolicActions

/-! # Applying the parabolic comparison to the induced term of Lemma 10.6 -/

noncomputable section
namespace BMSZ.Theory.ParabolicModel
open Module Orbit Analysis SYD Cayley.KS Analysis.SectionTen _root_.ILS

universe u
variable {D : LocalData} [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)] {J : ParabolicModel}
  {G : Type*} {A : WeakAC.{u} G} {X : Type u} [AddCommGroup X] [Module ℂ X]
  [TopologicalSpace X] {t : G → X →L[ℂ] X} {e : J.Levi}
  {s : Kind} {xs : DualPart} {q : Signs} {v : MarkedCycle}

/-- The induced term needed by Lemma 10.6, from the scoped comparison theorems
of Proposition 9.5 on the parabolic of (7.10). -/
theorem induced_weak (hJ : J ∈ D.parabolics) (h : Setup s xs q)
    (hs : J.s = s.dual) (ho : J.xs = DualPart.momentDescent xs (q.1+q.2))
    (hq : J.hp.adapted.space.gradingSignature = q)
    (ht : J.C.gradingSignature = MYD.finalSig s xs q)
    (he : J.restriction e ∈ J.source.bounded)
    (hv : diagrams (J.hp.adapted.row J.hs) (J.source.weak (J.restriction e)) = MYD.forget v)
    (hr : J.target.Presents J.hs A (J.normalized e) t) :
    A.has t (InducedWeak s xs q v) := by
  have hk := WavefrontInduction.rank J.hp hq ht
  have hp : 0 < finrank ℂ J.P := hk.symm ▸ h.good.kappa_pos h.part.sorted h.size
  have hc : second J.xs ≤ finrank ℂ J.P := by
    rw [ho,hk]
    exact h.good.kappa_ge h.part.sorted
  obtain ⟨hb,hw⟩ := prop_9_5 hJ hp hc he
  have hh := hr hb
  rw [hw,hv,hk,hs] at hh
  exact hh

end BMSZ.Theory.ParabolicModel

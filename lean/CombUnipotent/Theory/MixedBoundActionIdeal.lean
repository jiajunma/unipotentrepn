import CombUnipotent.Theory.MixedBoundGrowthCriterion
import CombUnipotent.Theory.GoodParameterPfaffian

/-! # The invariant intersection and both real components -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate

variable {D : LocalData} [LocalAssumptions D] {S : Stage}
  (P : Central.Parameters D S) (A : P.Action)


omit [LocalAssumptions D] in
theorem allowed (g : S.G) : P.F.Allowed (A.adj g).ad := by
  refine ⟨A.invariant g,?_⟩
  have h : Central.det S g * Central.det S g = 1 := FinalTwist.square S g
  rw [A.pfaffian]
  rcases mul_self_eq_one_iff.mp h with he|he
  · exact .inl (by rw [he,one_smul])
  exact .inr (by rw [he,neg_smul,one_smul])

theorem carries (g : S.G) : (A.adj g).Carries P.ideal P.ideal :=
  P.F.stable P.duflo P.χ (allowed P A g)

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [T2Space E] [BaireSpace E]
  {t : S.G →* (E →L[ℂ] E)} {δ : S.R →ₐ[ℂ] Module.End ℂ E}

include A in
theorem annihilates [IsNoetherianRing S.R] (h : Compatible S.dirs t δ)
    (hi : Analysis.Positive.Irreducible (fun g ↦ (t g).toLinearMap))
    (hc : Infinitesimal δ S.center.incl (S.center.character S.rows))
    {n : ℕ} (hu : Growth (Annihilator.ideal δ) n) (hl : ∀ d < n, ¬ Growth P.left d) :
    P.ideal ≤ Annihilator.ideal δ := by
  have : SeparatingDual ℂ E := Moment.separating
  obtain ⟨m,hm⟩ := criterion P.duflo ((GoodParameter.equations P).mpr hc) hu hl
  exact nilpotent h.derived hi (fun g ↦ (A.adj g).moves h (carries P A g)) hm

end BMSZ.Theory.MixedBound

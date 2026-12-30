import CombUnipotent.Howe.ScalarGraphBasis

/-! # Integral shifts in the two compact matrix groups -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Family
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD
open BMSZ.Analysis.OpenCell BMSZ.Analysis.OpenCell.Compact BMSZ.Analysis.OpenCell.Compact.Diagonal.Forms
open scoped Classical

open Module BMSZ.Analysis.Symplectic.Two
open scoped Matrix
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
set_option maxHeartbeats 3400000

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {ψ ξ : u.frame.native.large →* ℂ} {L : Sections R}

/-- Use the component of the actual coordinate to identify the two actions
on the primary space and to compute the weight on a principal word. -/
theorem graph_local (S : ScalarSection u ψ L) (hψ : u.frame.native.Natural ψ)
    {b : Bool} {n : ℕ} (m : 0 < SiegelBasis.degree b n)
    (E : SiegelWitt.Basis u (SiegelBasis.standard b n))
    {χ : R.native.K →* ℂ} {C : SiegelCasimir.Components L χ}
    (P : SiegelProper.Domain E S C n)
    (branch : ∀ G : SiegelGenerator.Chart S (SiegelBasis.standard b n) n, G.Z = E.Z → G.Branch C) :
    Nonempty (SiegelSteps.Local L χ n b) := by
  have : CompactSpace (SiegelProper.H (SiegelBasis.standard b n)) := P.sheet.space E
  have labels := SiegelOrthogonal.standard b n m (SiegelGeneration.standard b n)
  let cover := (F.phase k).large
  let a := SiegelCompact.actions E S cover hψ.continuous P.normalized
  have rank : Fintype.card (Fin (SiegelBasis.degree b n)) = if b then 2*n else 2*n+1 :=
    Fintype.card_fin _
  let G : SiegelGenerator.Chart S (SiegelBasis.standard b n) n := E.chart a rank
  let B := E.model (G := G) rfl
  have hG : SiegelGraph.Regular G := SiegelRotation.regular E cover P.normalized a rank
  have dirs : B.RealDirections := (E.balanced (G := G) rfl).directions cover hψ.continuous
  have d := B.derivatives P.normalized hG dirs
  have h := branch G rfl
  have char : χ = 1 ∨ ∀ t, χ t = (E.Z t).det := by
    cases b
    · rw [(P.sheet.ordinary rfl).1]
      exact Or.inr (SiegelTranslate.component E)
    exact Or.inl (P.sheet.quaternion rfl)
  have square : ∀ t, χ t ^ 2 = 1 := by
    cases b
    · rw [(P.sheet.ordinary rfl).1]
      exact SiegelSteps.determinant_square R
    rw [P.sheet.quaternion rfl]
    simp
  have sides : SiegelOne.Sides S C :=
    SiegelOne.sides E P.normalized (by
      intro t c hc
      rcases char with he|he
      · rw [he]; rfl
      rw [he,he,hc]) (fun v hv ↦ (P.support v).mp hv)
  have pairs : SiegelHighest.Paired (SiegelBasis.standard b n) := SiegelBasis.paired rfl
  have words := SiegelPrincipalWord.weight E a rank d h m pairs ⟨square,char⟩
  have spec := SiegelColumns.spectrum P a rank d h labels
  have pw := SiegelOne.peter E G rfl hG d h sides spec words
  exact ⟨((G.columns d h).compact pw).localTypes⟩

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar

import CombUnipotent.Theory.GoodIntegralCompactParameters

/-! # Rallis comparison is independent of the order and realization of the factors -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology ContDiff
open scoped Classical ComplexConjugate

namespace Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R}

open Analysis.StarExact Analysis.StarExact.IntegralTests
open Family.SiegelFactors
attribute [local instance] StarExact.full_smul

theorem reindex (Q : F.SiegelFactors) (σ : Characters s ≃ Characters s)
    (x : ∀ i, (Q.series (σ i)).X) (i : Characters s) :
    ContinuousLinearEquiv.piCongrLeft ℂ (fun j ↦ (Q.series j).X) σ x (σ i) = x i :=
  Equiv.piCongrLeft_apply_apply (fun j ↦ (Q.series j).X) σ x i

theorem decomposition (P Q : F.SiegelFactors) (e : flag P = flag Q)
    (d : P.Decomposition) : Q.Decomposition := by
  obtain ⟨σ,hσ⟩ := match_parameters P Q e
  let B := fun i ↦ Classical.choice (hσ i)
  cases d with
  | direct hs a ha he =>
    obtain ⟨v,hv⟩ := P.direct (L := fun i ↦ Q.series (σ i)) B a ha he
    let r := ContinuousLinearEquiv.piCongrLeft ℂ (fun j ↦ (Q.series j).X) σ
    let T := v.trans r
    refine .direct hs T.toContinuousLinearMap T.bijective (fun g z ↦ ?_)
    funext j
    obtain ⟨i,rfl⟩ := σ.surjective j
    change r (v (piAct F.action g z)) (σ i) = (Q.series (σ i)).τ g (r (v z) (σ i))
    unfold r
    rw [reindex,reindex,hv]
    rfl
  | residual hs Z signs f p hi hf hsurj hk he =>
    have h₁ : σ (first s) = first s := by
      have hm := (σ (first s)).isLt
      have he := (first s).isLt
      simp only [hs,reduceCtorEq,or_self,↓reduceIte] at hm he
      exact Fin.ext (by omega)
    have hB := hσ (first s)
    rw [h₁] at hB
    obtain ⟨M⟩ := hB
    obtain ⟨a,b,h₁,h₂,h₃,h₄,h₅⟩ := P.residual M Z f p hi hf hsurj hk he
    exact .residual hs Z signs a b h₁ h₂ h₃ h₄ h₅

theorem decomposition_iff (P Q : F.SiegelFactors) (e : flag P = flag Q) :
    P.Decomposition ↔ Q.Decomposition :=
  ⟨decomposition P Q e,decomposition Q P e.symm⟩

end Directional

end BMSZ.Theory.GoodIntegral

import CombUnipotent.Theory.WavefrontRepresentatives
import CombUnipotent.Theory.WavefrontGeometry

/-! # Separating the analytic sections from the registered representative -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace WavefrontRow

open GoodIntegral.Directional
open InductionStep.ClassicalGroup

variable {A : Stage} {UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} (D : LocalData) (Z : Weak.Diagrams A.toClassicalGroup UG RG s xs q i)
  (X : Smooth A) (u : Z.family.Coordinates k)

/-- No wavefront or support condition is imposed on the analytic data. -/
abbrev Analytic (ψ : u.frame.native.large →* ℂ) :=
  GeometryWith Z X k u ψ (fun {_} _ _ _ _ ↦ Unit)

variable {D Z X u} {ψ : u.frame.native.large →* ℂ} {L : Sections RG} {Y : Sections UG}
  {Γ Δ : Evidence UG}

set_option maxHeartbeats 1600000 in
theorem install (z : GeometryWith Z X k u ψ Γ L Y) (w : Δ Y.τ) :
    GeometryWith Z X k u ψ Δ L Y := by
  cases z with
  | chart R R' hpr L₁ L₂ hπ₀ hσ₀ hl hr' hc₁' hc₂' hs₁ hs₂ hT₁ hT₂ hσ hπ _ =>
    exact .chart R R' hpr L₁ L₂ hπ₀ hσ₀ hl hr' hc₁' hc₂' hs₁ hs₂ hT₁ hT₂ hσ hπ w

theorem analytic (z : GeometryWith Z X k u ψ Γ L Y) : Analytic Z X u ψ L Y :=
  install z ()

theorem with_pair [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
    [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)] (h : Setup s xs q) (z : Analytic Z X u ψ L Y)
    (reg : Represented Z u D X.π Y.τ) : SectionGeometry Z X k u ψ L Y := by
  obtain ⟨p,sv,ind⟩ := reg.comparisons Z u
  obtain ⟨b,t⟩ := (comparisons_iff _).mp ind
  exact install z (fun ha ↦ of_split Z u p h ha sv b t)

theorem section_represented (r : Result X) (z : Section D Z X u ψ L Y) :
    Represented Z u D X.π Y.τ := by
  let : UniformSpace X.E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.E := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace X.E := r.complete
  let S : Sections A.toClassicalGroup := ⟨X.E,X.π⟩
  obtain ⟨p,hp⟩ := pair z
  exact Represented.self Z u (S := S) (T := Y) p hp

end WavefrontRow
end BMSZ.Theory

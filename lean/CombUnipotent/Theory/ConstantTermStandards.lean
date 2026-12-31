import CombUnipotent.Theory.ConstantTermStages

/-! # Recover parabolic transfer from the two standard filtrations on a common Levi -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open UnitaryLift (ShortExact)
namespace CharacterSpace

variable {G M I J : Type} [Group G] [Group M] {X : CharacterSpace G}
    {Y : CharacterSpace M} {D : LocalData} [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)]
    {π : I → Action G} {σ : J → Action M} {w v : I →₀ ℕ} {A : Action G}
    {p : Parabolic M G} {a : J →₀ ℂ} {c : I →₀ ℂ}

namespace Parabolic

/-- A direct ordinary induction, or two ordinary inductions of the
same virtual representation of a smaller Levi. Sums and scalar
multiples allow singular and virtual standard characters. -/
inductive Presentation (D : LocalData) (p : Parabolic M G)
    (σ : J → Action M) (π : I → Action G) : (J →₀ ℂ) → (I →₀ ℂ) → Prop
  | ordinary {a : J →₀ ℂ} {c : I →₀ ℂ} (models : p.Virtual σ π a c) : Presentation D p σ π a c
  | stages {H L : Type} [Group H] {τ : L → Action H} {z : L →₀ ℂ}
      {q : Parabolic H M} {d : Parabolic H G} (chart : Stages p q d)
      (reg : q ∈ D.traceModels H M) (direct : d ∈ D.traceModels H G)
      (bottom : q.source ∈ D.characters H) {a : J →₀ ℂ} {c : I →₀ ℂ}
      (left : q.Virtual τ σ z a) (right : d.Virtual τ π z c) :
      Presentation D p σ π a c
  | add {a b : J →₀ ℂ} {c d : I →₀ ℂ} (l : Presentation D p σ π a c) (r : Presentation D p σ π b d) :
      Presentation D p σ π (a + b) (c + d)
  | smul (z : ℂ) {a : J →₀ ℂ} {c : I →₀ ℂ} (l : Presentation D p σ π a c) :
      Presentation D p σ π (z • a) (z • c)

theorem Presentation.transfer_eq (hp : p ∈ D.traceModels M G)
    (hs : p.source ∈ D.characters M) (ht : p.target ∈ D.characters G)
    (t : Presentation D p σ π a c) :
    p.transfer (p.source.record σ a) = p.target.record π c := by
  induction t with
  | ordinary models => exact models.transfer_eq hp hs ht
  | stages chart reg direct bottom left right =>
    exact chart.comparison (left.transfer_eq reg bottom (chart.middle ▸ hs))
      (right.transfer_eq direct (chart.bottom ▸ bottom) (chart.top ▸ ht))
  | add _ _ ih jh => rw [map_add,map_add,map_add,ih,jh]
  | smul z _ ih => rw [map_smul,map_smul,map_smul,ih]

end Parabolic
end CharacterSpace

end BMSZ.Theory

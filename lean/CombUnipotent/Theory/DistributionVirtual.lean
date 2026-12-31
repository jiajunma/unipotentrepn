import CombUnipotent.Theory.DistributionFiltration

/-! # Evaluate virtual standard characters via filtrations of actual normalized inductions -/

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
    {Y : CharacterSpace M} {D : LocalData}
    [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)]
    {π : I → Action G} {σ : J → Action M} {w v : I →₀ ℕ} {A : Action G}
    {p : Parabolic M G} {a : J →₀ ℂ} {c : I →₀ ℂ}

namespace Parabolic

/-- A finite formal combination of pairs consisting of a smooth
representation and its ordinary normalized induction. Each term
is read from two actual filtrations. There is no equality of traces
or of transfer maps among the constructors. -/
inductive Virtual (p : Parabolic M G) (σ : J → Action M) (π : I → Action G) :
    (J →₀ ℂ) → (I →₀ ℂ) → Prop
  | zero : Virtual p σ π 0 0
  | ordinary {B : Action M} {V : Action G} {n : J →₀ ℕ} {m : I →₀ ℕ}
      (model : (B,V) ∈ p.models)
      (left : p.source.Filtration σ B n) (right : p.target.Filtration π V m) :
      Virtual p σ π (complexify n) (complexify m)
  | add {a b c d} (t : Virtual p σ π a c) (u : Virtual p σ π b d) :
      Virtual p σ π (a + b) (c + d)
  | smul (z : ℂ) {a c} (t : Virtual p σ π a c) :
      Virtual p σ π (z • a) (z • c)

namespace Virtual
variable (hp : p ∈ D.traceModels M G)
    (hs : p.source ∈ D.characters M) (ht : p.target ∈ D.characters G)

include hp hs ht

omit hCharacterIndependent in
theorem transfer_eq (t : p.Virtual σ π a c) :
    p.transfer (p.source.record σ a) = p.target.record π c := by
  induction t with
  | zero => simp
  | ordinary model left right =>
      rw [← left.character hs, ← right.character ht,transfer_trace hp model]
  | add _ _ ih jh => rw [map_add,map_add,map_add,ih,jh]
  | smul z _ ih => rw [map_smul,map_smul,map_smul,ih]

theorem unique {b : p.target.Block I} {d : I →₀ ℂ}
    (u : p.Virtual σ b.π a c) (v : p.Virtual σ b.π a d) : c = d :=
  b.injective ht ((u.transfer_eq hp hs ht).symm.trans (v.transfer_eq hp hs ht))

end Virtual
end Parabolic
end CharacterSpace

end BMSZ.Theory

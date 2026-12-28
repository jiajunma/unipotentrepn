import CombUnipotent.Theory.ParabolicTraceSupport

/-! # Realizing an ordinary normalized induction by smooth sections -/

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


/-- A smooth model of the two actions. Fullness only concerns smooth
equivariant functions. No character identity or operator kernel is prescribed. -/
structure Normalized (c : Chart p) (X : Action M) (Y : Action G) where
  W : c.P →* (X.V →L[ℂ] X.V)
  strong : ∀ x, Continuous fun a ↦ W a x
  weighted : ∀ l n x, W ⟨_,c.inside l n⟩ x =
    (Real.sqrt (p.modulus l) : ℂ) • X.act l x
  orbit : ∀ x, Continuous fun l ↦ X.act l x
  ev : G → Y.V →L[ℂ] X.V
  right : ∀ h g y, ev g (Y.act h y) = ev (g * h) y
  cov : ∀ (a : c.P) g y, ev (a.val * g) y = W a (ev g y)
  joint : Continuous fun z : Y.V × G ↦ ev z.2 z.1
  detects : ∀ y, (∀ g, ev g y = 0) → y = 0
  full : ∀ φ : G → X.V, (∀ (a : c.P) g, φ (a.val * g) = W a (φ g)) →
    (∀ (L : X.V →L[ℂ] ℂ) n, Extension.order {d | Direction d} (fun g ↦ L (φ g)) n) →
    ∃ y, ∀ g, ev g y = φ g

namespace Normalized
variable {c : Chart p} {X : Action M} {Y : Action G} (v : Normalized c X Y)

def compactEval : Evaluations p.K X.V Y.V where
  ev k := v.ev k.val
  joint := v.joint.comp (continuous_fst.prodMk
    (continuous_subtypeVal.comp continuous_snd))
  separate y hy := v.detects y fun g ↦ by
    obtain ⟨a,k,rfl⟩ := c.cover g
    rw [v.cov,hy k,map_zero]

def kernel (f : p.target.test) (k t : p.K) (x : X.V) (L : X.V →L[ℂ] ℂ) : ℂ :=
  ∫ a : c.P, f.val (k.val⁻¹ * a.val * t.val) * L (v.W a x) ∂c.dp

end Normalized

end BMSZ.Theory.CharacterSpace.Parabolic

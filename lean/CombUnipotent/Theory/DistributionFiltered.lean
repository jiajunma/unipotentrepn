import CombUnipotent.Theory.DistributionFiltration
import CombUnipotent.Theory.DistributionTransport

/-! # Projection along a filtered quotient and its conjugate -/

namespace BMSZ.Theory.CharacterSpace
open BMSZ.Theory
open BMSZ.Theory.Langlands (pull)
open BMSZ.Theory.UnitaryLift (ShortExact)

namespace Filtration

/-- A block filtration is a composition series because its factors are simple. -/
theorem length_of_block {G I : Type} [Group G] {X : CharacterSpace G} {b : X.Block I}
    {U : Action G} {w : I →₀ ℕ} (h : X.Filtration b.π U w) :
  GoodCoinvariant.Length X.category U := by
  induction h with
  | zero h e => exact .zero e
  | step i u m a t ih => exact .step u.member m a t (b.simple i) ih

end Filtration

namespace Block

/-- Apply additivity along the quotient filtration and its pullback. The projection
only needs to be specified on their simple factors. -/
theorem select_filtered {G I : Type} [Group G] {X : CharacterSpace G} (b : X.Block I)
    (add : X.Additive) (f : G →* G) (stable : ∀ U ∈ X.cw, pull f U ∈ X.cw)
    (P : (X.test →ₗ[ℂ] ℂ) →ₗ[ℂ] (X.test →ₗ[ℂ] ℂ))
    (fixed : ∀ i, P (X.trace (b.π i)) = X.trace (b.π i))
    (kill : ∀ i, P (X.trace (pull f (b.π i))) = 0)
    {V W : Action G} {w : I →₀ ℕ} (v : V ∈ X.cw)
    (h : X.Filtration b.π W w) (u : ShortExact (pull f W) V W) :
  P (X.trace V) = X.trace W := by
  have aux : ∀ {Y : Action G} {m : I →₀ ℕ}, X.Filtration b.π Y m →
      P (X.trace Y) = X.trace Y ∧ P (X.trace (pull f Y)) = 0 := by
    intro Y m r
    induction r with
    | zero hy e =>
        constructor
        · rw [add.1 _ hy e, map_zero]
        · rw [add.1 _ (stable _ hy) e, map_zero]
    | step i a hy hi t ih =>
        constructor
        · rw [add.2 _ a.member _ hy _ hi t, map_add, ih.1, fixed i]
        · rw [add.2 _ (stable _ a.member) _ (stable _ hy) _ (stable _ hi)
              (pullExact f t), map_add, ih.2, kill i, zero_add]
  rw [add.2 _ (stable _ h.member) _ v _ h.member u, map_add, (aux h).2,
    (aux h).1, zero_add]

end Block
end BMSZ.Theory.CharacterSpace

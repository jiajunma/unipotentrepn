import CombUnipotent.AC.PacketObjects
import CombUnipotent.AC.PacketTails
import CombUnipotent.AC.PacketChooseFibre
import CombUnipotent.AC.PacketAssemble

noncomputable section
namespace BMSZ.AC.PacketDescent
open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open Construction DualPart
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
open Orbit Counting Quaternionic SignatureCounts

variable {T A B : Type} [Finite T] [Finite A] [Finite B]
variable {xs : DualPart} {k : Analysis.Kind} {z : Orbit.Signs}

/-- The PC5 comparison gives an injection respecting the intermediate label. -/
theorem orthogonal_label_embedding
    (f : A → T) (g : Labels xs k z → Option T)
    (j : T → ℕ) (r : T → Bool) (a b : T → ℤ)
    (h : ∀ t, Nat.card {i : A // f i = t} ≤ capacity (j t) (r t) (a t) (b t))
    (hc : ∀ t, 0 ≤ a t → 0 ≤ b t →
      Nonempty ((Tails (j t) (r t) ((a t).toNat, (b t).toNat) × Bool) ↪
        {i : Labels xs k z // g i = some t})) :
    ∃ u : A ↪ Labels xs k z, ∀ i, g (u i) = some (f i) := by
  classical
  refine assemble_optional_fibres f g (fun t => ?_)
  exact embed_via_columns (A := {i : A // f i = t})
    (B := {i : Labels xs k z // g i = some t})
    (j t) (r t) (a t) (b t) (h t) (hc t)

end BMSZ.AC.PacketDescent

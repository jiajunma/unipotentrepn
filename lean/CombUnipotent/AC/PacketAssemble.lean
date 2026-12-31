import CombUnipotent.AC.PacketObjects
import CombUnipotent.AC.PacketTails
import CombUnipotent.AC.PacketDisjoint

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

/-- Assemble separated fibre choices with unused target labels allowed. -/
theorem assemble_optional_fibres (f : A → T) (g : B → Option T)
    (e : ∀ t, Nonempty ({i : A // f i = t} ↪ {j : B // g j = some t})) :
    ∃ u : A ↪ B, ∀ i, g (u i) = some (f i) := by
  classical
  apply join_fibre_embeddings (fun i => some (f i)) g
  intro t
  cases t with
  | none =>
      refine ⟨fun x => ?_, ?_⟩
      · exact (Option.some_ne_none _ x.2).elim
      · intro a b _
        exact (Option.some_ne_none _ a.2).elim
  | some t =>
      let emb := Classical.choice (e t)
      refine ⟨fun x => emb ⟨x.1, Option.some.inj x.2⟩, ?_⟩
      intro a b hab
      apply Subtype.ext
      have h₁ := emb.injective hab
      have h₂ := congrArg Subtype.val h₁
      exact h₂

end BMSZ.AC.PacketDescent

import CombUnipotent.AC.PacketObjects
import CombUnipotent.AC.PacketTails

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

/-- Combining injective labellings in each fibre preserves the intermediate label. -/
theorem join_fibre_embeddings (f : A → T) (g : B → T)
    (e : ∀ t, {i : A // f i = t} ↪ {j : B // g j = t}) :
    ∃ u : A ↪ B, ∀ i, g (u i) = f i := by
  have hcompat : ∀ (t : T) (a : A) (ha : f a = t),
      (e t ⟨a, ha⟩).val = (e (f a) ⟨a, rfl⟩).val := by
    intro t a ha
    subst t
    rfl
  have hinj : Function.Injective (fun i : A => (e (f i) ⟨i, rfl⟩).val) := by
    intro i j hij
    have hfi : f i = f j := ((e (f i) ⟨i, rfl⟩).property).symm.trans ((congrArg g hij).trans (e (f j) ⟨j, rfl⟩).property)
    have hsub : (⟨i, rfl⟩ : {a : A // f a = f i}) = ⟨j, hfi.symm⟩ := by
      apply (e (f i)).injective
      apply Subtype.ext
      exact hij.trans (hcompat (f i) j hfi.symm).symm
    exact congrArg Subtype.val hsub
  exact ⟨⟨fun i => (e (f i) ⟨i, rfl⟩).val, hinj⟩, fun i => (e (f i) ⟨i, rfl⟩).property⟩

end BMSZ.AC.PacketDescent

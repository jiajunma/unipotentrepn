import CombUnipotent.Theory.InductionFamily
import CombUnipotent.Theory.InductionExceptional

/-! # Theorem 2.3 with the same induction map for sections, associated cycles and the class bijection -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open _root_.ILS FinalTwist MeasureTheory
open Analysis.StarExact Analysis.QuotientDual Topology

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)]
  [hNormalizedCenter : Fact (LocalData.NormalizedCenterOn D)]
  [hInducedSupport : Fact (LocalData.InducedSupportOn D)]
  [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)] [hLinearModels : Fact (LocalData.LinearModelsOn D)] {xs : DualPart} {s : Kind}
  {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}

namespace ParabolicFamily
variable (b : ParabolicFamily D C h z L) (g : ConstructionModel D C)
    (d : b.Registered) (k : CharacterAgreement b.ambient)
include g k d

/-- The bijection on classes, the section model, unitarity, and the
cycle calculation all use the same map. No packet-support hypothesis
on the induced action or extra signature inequality is needed. -/
theorem theorem_2_3 : ∃ f, (k.model g (b.tested d)).Conclusion f ∧
    ∀ a, C.ac xs s z (b.ind a) = C.ac xs s z (f a).val := by
  let e := b.tested d
  obtain ⟨f,hb,hi⟩ := k.induced_cycle g e b.fits
  have hn (a) : FromLevi s b.linear a.1 (T.rep s (reduced xs s z) a.2.val)
      (T.rep s z (f a).val) :=
    (b.sections a).realize.1.pull (hi a).2.some
  refine ⟨f,⟨hb, ?_, (fun a ↦ (hi a).2), hn, ?_⟩, fun a ↦ (hi a).1⟩
  · obtain ⟨_,_,_,hc⟩ := (k.reduce g e).induction b.fits (g.realized h.good (reduced xs s z))
    exact hc
  · intro x
    obtain ⟨a,rfl⟩ := hb.surjective x
    exact (hn a).unitary b.bad b.registered
      (g.theorem_2_1_good h.good (reduced xs s z) (k.reduce g e).residual a.2)
      (f a).property.irr.2

/-- Both primitive ideals, when there are two candidates in type D*. -/
theorem union {C' : Charts T} (p : OrientedPair D C C' xs s z) :
    ∃ f : L.model.U × C.Residual xs s z ≃
        {a : T.A // C.Belongs xs s z a ∨ C'.Belongs xs s z a},
      (∀ a, FromLevi s b.linear a.1 (T.rep s (reduced xs s z) a.2.val) (T.rep s z (f a).val)) ∧
      (∀ a, C.ac xs s z (b.ind a) = C.ac xs s z (f a).val) ∧
      ∀ a, C.Belongs xs s z a ∨ C'.Belongs xs s z a →
        UnitaryLift.Unitarizable (T.rep s z a) := by
  obtain ⟨f,hf,hc⟩ := b.theorem_2_3 g d k
  exact ⟨(Equiv.ofBijective f hf.bijective).trans p.classes,hf.normalized,hc,
    fun a ha ↦ hf.unitary ⟨a,(p.whole a).mp ha⟩⟩

end ParabolicFamily

end BMSZ.Theory

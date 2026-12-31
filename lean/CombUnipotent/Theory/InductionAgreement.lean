import CombUnipotent.Theory.InductionDouble

/-! # Recover Theorem 2.3 without supplying packet multiplicities, a wall cut or a normalizing square -/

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
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)] [hLinearModels : Fact (LocalData.LinearModelsOn D)] {xs : DualPart} {s : Kind}
  {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}
open PacketWeight
open Counting.Continuation
open scoped TensorProduct

variable {b : AmbientInduction D C h z L} {R S : Type}
  {rel : C.Unip xs s z → S → Prop}

/-- Ambient character comparisons for the three cases of §12.1.
They concern the actual induced representations. In the second case
the restriction formula is used only after counting the good packet. -/
inductive CharacterAgreement (b : AmbientInduction D C h z L) : Prop where
  | single (ht : twists (good xs s) s = 1)
      (hc : Connected D (C.Unip xs s z) xs s z .I)
      (hr : Connected D (C.Residual xs s z) (good xs s) s (reduced xs s z) .I)
      (d : CharacterWall b (R := C.Residual xs s z) Eq)
      (k : ∀ x y, d.Agrees x y y)
  | double (ht : twists (good xs s) s = 2)
      (p : Sheet D (C.Unip xs s z)) (q : Sheet D (C.Residual xs s z))
      (hc : Connected D p.sub xs s z .I)
      (hr : Connected D q.sub (good xs s) s (reduced xs s z) .I)
      (d : CharacterWall b (R := q.sub) p.system.lies)
      (k : (∀ v, q.system.det v ≠ v) → ∀ x v y, q.system.lies v y → d.Agrees x v y)
      (t : DeterminantIdentity b p q)
  | oriented (ht : TwoOrbits xs s) (p : Sheet D (C.Unip xs s z))
      (a : p.system.Oriented) (hc : Connected D {y // a.first y} xs s z .I)
      (hr : Connected D (C.Residual xs s z) (good xs s) s (reduced xs s z) .I)
      (d : CharacterWall b (R := C.Residual xs s z)
        (fun x (y : {y // a.first y}) ↦ p.system.lies x y.val))
      (k : ∀ x y, d.Agrees x y y)

namespace CharacterAgreement
variable (g : ConstructionModel D C) (e : b.Tested) (k : CharacterAgreement b)

omit hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels in
include g k in
theorem reduce : ReductionIdentity b.bad z (b.multiplicity e) := by
  cases k with
  | single ht hc hr d h =>
    obtain ⟨w,hw⟩ := d.single e h
    exact .single ht hc hr w hw
  | double ht p q hc hr d h₀ t =>
    have hv : Full D (C.Residual xs s z) (good xs s) s (reduced xs s z) := by
      rw [Full,ite_eq_right (by omega)]
      exact ⟨q.model,q.member,⟨q.identify⟩,hr⟩
    have hp := hv.exhaust h.good (g.realized h.good (reduced xs s z))
    have := hr.finite
    have hcard : Nat.card (C.Residual xs s z) = 2 * Nat.card q.sub := by
      rw [← Nat.card_eq_of_bijective _ hp.1,
        card_labels (dp := good xs s) h.good,ht,(hr.residual h.good).card h.good]
      rfl
    have f := q.system.saturated.mp hcard
    obtain ⟨w,hn,hw⟩ := d.double e f (h₀ f) t
    exact .double ht p q hc hr w hn hw
  | oriented ht p a hc hr d h =>
    obtain ⟨w,hw⟩ := d.oriented e p a h
    exact .oriented ht p a hc hr w hw

def model (g : ConstructionModel D C) (e : b.Tested)
    (k : CharacterAgreement b) : MixedModel D C h z L :=
  b.mixed e (k.reduce g e)

theorem theorem_2_3 (hf : Fits xs s z) :
    ∃ f, (k.model g e).Conclusion f :=
  (k.model g e).theorem_2_3 g hf

end CharacterAgreement

end BMSZ.Theory

import CombUnipotent.Theory.MixedModel

/-! # Classification, cardinality and unitarity in the six non-type-A towers -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)] [hLinearModels : Fact (LocalData.LinearModelsOn D)] {xs : DualPart} {s : Kind}
  {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T}

theorem bad_nil (o : OrbitInput xs (root s)) : bad xs s = [] := by
  have he : xs.filter (fun x ↦ !(x%2 == (oddRows (root s)).toNat)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro k hk
    simp [o.row_mod k hk]
  rw [bad,glColumns,halfOther,he]
  rfl

/-- Forgetting the unique empty bad painting gives precisely the
good labels, with the determinant index unchanged. -/
def no_bad (h : DualOrbit xs (root s)) (o : OrbitInput xs (root s)) (z : Signs) :
    Induced h z ≃ Labels xs s z := by
  have hg : good xs s = xs := List.filter_eq_self.mpr
    (fun k hk ↦ beq_iff_eq.mpr (o.row_mod k hk))
  have hc : Nat.card (Bad.PAP (badDiagram h) s) = 1 := by
    refine (Bad.card_GL h.gl_sorted (Bad.valid_gl h)).trans ?_
    change Bad.glCount (bad xs s) s = 1
    rw [bad_nil o]
    simp [Bad.glCount,first]
  let a := (Nat.card_eq_one_iff_exists.mp hc).choose
  have ha := (Nat.card_eq_one_iff_exists.mp hc).choose_spec
  have hn : nb xs s = 0 := by simp [nb,bad_nil o]
  have hf : Fits xs s z := by simp [Fits,hn]
  have hr : reduced xs s z = z := by simp [reduced,TypeA.residual,hn]
  rw [Induced,ite_eq_left hf,hr,hg]
  exact ⟨Prod.snd,fun y ↦ (a,y),fun x ↦ Prod.ext (ha x.1).symm rfl,fun _ ↦ rfl⟩

/-- The alternatives have disjoint hypotheses. In particular one
does not have to supply an induction model on an excluded signature. -/
structure PacketInput (D : LocalData) [Fact (LocalData.CliffordOn D)] (C : Charts T)
    (h : DualOrbit xs (root s)) (z : Signs) : Prop where
  outside : ¬Fits xs s z → Whole D (C.Unip xs s z) xs s z
  pure : Fits xs s z → OrbitInput xs (root s) → Full D (C.Unip xs s z) xs s z
  mixed : Fits xs s z → ¬OrbitInput xs (root s) →
    ∃ L : A.Linear, Nonempty (MixedModel D C h z L)

namespace ConstructionModel
variable (g : ConstructionModel D C) (e : PacketInput D C h z)
include g e

theorem classification :
    Nonempty (Induced h z ≃ C.Unip xs s z) ∧
    Construction.count? xs s z = some (Nat.card (C.Unip xs s z)) ∧
    C.Unitarity xs s z := by
  by_cases hf : Fits xs s z
  · by_cases ho : OrbitInput xs (root s)
    · have hg := g.theorem_3_16 ho z (e.pure hf ho)
      exact ⟨⟨(no_bad h ho z).trans (Equiv.ofBijective _ hg.bijective)⟩,hg.cardinal,hg.unitary⟩
    · obtain ⟨L,⟨b⟩⟩ := e.mixed hf ho
      obtain ⟨_,hc⟩ := b.theorem_2_3 g hf
      exact ⟨⟨b.classes g hf⟩,hc.count,hc.unitary⟩
  · obtain ⟨he,hc⟩ := (e.outside hf).missing hf
    have hi : IsEmpty (Induced h z) := by rw [Induced,ite_eq_right hf]; infer_instance
    simpa using
      (show Nonempty (Induced h z ≃ C.Unip xs s z) ∧
          Construction.count? xs s z = some 0 ∧ C.Unitarity xs s z from
        ⟨⟨Equiv.equivOfIsEmpty _ _⟩,hc,fun a ↦ he.false a |>.elim⟩)

theorem theorem_2_1 : C.Unitarity xs s z := (g.classification e).2.2

end ConstructionModel

end BMSZ.Theory

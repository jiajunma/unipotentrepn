import CombUnipotent.Theory.ReductionSheets

/-! # Obtain the connected induction map itself from a linear geometric cut -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

variable {D : LocalData} {xs : DualPart} {s : Kind}
  {h : DualOrbit xs (root s)} {L : A.Linear} {z : Signs} {U V R S : Type}
open Counting.Continuation
open scoped TensorProduct

/-- Connected induction into the ambient Grothendieck space.
The geometric cut is an inclusion of vectors in a span. It says
nothing about signs or multiplicities of irreducibles in a vector. -/
structure ReductionWall (m : BadModel D h L) (R S : Type) where
  model : WallProduct
  left : L.model.U → model.U
  first : m.Factor left
  right : R ↪ model.R
  view : S ↪ model.S
  cut : ∀ x y, model.wall (model.b.irr (left x) ⊗ₜ[ℂ] model.g.irr (right y)) ∈
    Submodule.span ℂ (model.t.irr '' Set.range view)

namespace ReductionWall
variable {m : BadModel D h L} (b : ReductionWall m R S)

theorem lands {u} (hu : u ∈ Set.range b.left) (v : R) :
    ∃ t : S, b.view t = b.model.join (u,b.right v) := by
  obtain ⟨x,rfl⟩ := hu
  have H := b.cut x v
  rw [b.model.join_irr,b.model.t.irr.self_mem_span_image] at H
  exact H

def joint (a : Set.range b.left × R) : S := (b.lands a.1.property a.2).choose

def lower (a : L.model.U × R) : S := b.joint (⟨_,a.1,rfl⟩,a.2)

theorem lower_class (x : L.model.U) (y : R) :
    b.model.wall (b.model.b.irr (b.left x) ⊗ₜ[ℂ] b.model.g.irr (b.right y)) =
      b.model.t.irr (b.view (b.lower (x,y))) := by
  rw [b.model.join_irr]
  exact congrArg _ (b.lands (Set.mem_range_self x) y).choose_spec.symm

theorem unique (x : L.model.U) (y : R) (t : S) :
    b.model.wall (b.model.b.irr (b.left x) ⊗ₜ[ℂ] b.model.g.irr (b.right y)) =
      b.model.t.irr (b.view t) ↔ b.lower (x,y) = t := by
  rw [b.lower_class,b.model.t.irr.injective.eq_iff,b.view.injective.eq_iff]

def onPackets : OnPackets b.joint where
  model := b.model
  left := Function.Embedding.subtype _
  right := b.right
  view := b.view
  square x y := (b.lands x.property y).choose_spec

theorem split : m.Factor (Set.rangeFactorization b.left) := by
  rcases b.first with hq|⟨P,hP,t,ht⟩
  · exact Or.inl hq
  · exact Or.inr ⟨P,hP,t ∘ Subtype.val,ht⟩

variable [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)]

def diagram : Diagram h b.lower := m.diagram b.split b.onPackets (fun _ _ ↦ rfl)

theorem bijective (hc : Connected D S xs s z .I)
    (hr : Connected D R (good xs s) s (reduced xs s z) .I)
    (hf : Fits xs s z) : Function.Bijective b.lower :=
  b.diagram.thm_2_20 hc hr hf

end ReductionWall

end BMSZ.Theory

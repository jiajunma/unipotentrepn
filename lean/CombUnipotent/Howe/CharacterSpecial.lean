import CombUnipotent.Howe.CharacterRestriction
import CombUnipotent.Theory.FineCW

/-! # The special orthogonal character category and the full chart comparisons -/

noncomputable section
namespace BMSZ.Theory.CharacterSpace
open Analysis (Kind)
open Analysis.SectionTen.InductionStep ClassicalGroup
open Orbit InducedUnitary Orthogonal
open FinalTwist (determinant)
open FineCW (induced extension inChart)
open WavefrontRow.Incidence.Germs.Column (testFunctions)
open Langlands

variable {S : Stage} {d : S.toClassicalGroup.CoverData}
    {A : CharacterSpace (SpecialGroup S)}

/-- Both end terms are recognized by inducing the given strict sequence.
The group on which each end term is tested remains the determinant kernel. -/
theorem category_of_special
    (m : ∀ Y, Y ∈ A.cw ↔ CasselmanWallach d (operators (induced (determinant S).val Y))) :
    FinePure.Category A where
  closed t b := by
    obtain ⟨r, _, _⟩ := FineCW.induced_exact (determinant S).val t
    exact (m _).mpr (smooth_ends r ((m _).mp b)).1
  quotient t b := by
    obtain ⟨r, _, _⟩ := FineCW.induced_exact (determinant S).val t
    exact (m _).mpr (smooth_ends r ((m _).mp b)).2

/-- A forward test suffices in a subcategory already closed at both ends. -/
theorem finite_of_special (h : S.sig.kind = .B ∨ S.sig.kind = .D)
    (c : FinePure.Category A)
    (m : ∀ Y ∈ A.cw, CasselmanWallach d (operators (induced (determinant S).val Y))) :
    A.category.FiniteLength := by
  intro Y y
  obtain ⟨l, r⟩ := FineCW.induced_chains h Y (m Y y)
  exact length_of_chains c y l r

/-- The smooth objects on the determinant kernel are the actions with
smooth finite coset induction to the full stage. -/
def onKernel (d : S.toClassicalGroup.CoverData)
    (τ : Action (SpecialGroup S) → (testFunctions (SpecialGroup S) →ₗ[ℂ] ℂ)) :
    CharacterSpace (SpecialGroup S) :=
  ⟨testFunctions (SpecialGroup S),
    {Y | CasselmanWallach d (operators (induced (determinant S).val Y))}, τ⟩

/-- The same category consists exactly of closed subrepresentations
of the restrictions of full smooth objects. -/
theorem onKernel_iff (τ : Action (SpecialGroup S) → (testFunctions (SpecialGroup S) →ₗ[ℂ] ℂ))
    (Y : Action (SpecialGroup S)) :
    Y ∈ (onKernel d τ).cw ↔
      ∃ X : Action S.G, CasselmanWallach d (operators X) ∧
        ∃ f : Y.V →L[ℂ] X.V, Y.Intertwines (pull (SpecialGroup S).subtype X) f ∧
          Topology.IsClosedEmbedding f :=
  FineCW.induced_iff_embedded (determinant S) (FinalTwist.square S) Y

/-- The two end closures and all lengths on the actual group,
including an empty orthogonal stage. -/
theorem onKernel_finite (d : S.toClassicalGroup.CoverData)
    (τ : Action (SpecialGroup S) → (testFunctions (SpecialGroup S) →ₗ[ℂ] ℂ))
    (h : S.sig.kind = .B ∨ S.sig.kind = .D) :
    FinePure.Category (onKernel d τ) ∧ (onKernel d τ).category.FiniteLength := by
  have c : FinePure.Category (onKernel d τ) := category_of_special (d := d) (fun _ ↦ Iff.rfl)
  exact ⟨c, finite_of_special (d := d) h c (fun _ y ↦ y)⟩

variable {T : Tower} {C : Charts T} {s : Kind} {z : Signs}

/-- All the prescribed summands use the original chart and inclusion.
This proves their membership before taking a series. -/
theorem onKernel_piece (τ : Action (SpecialGroup S) → (testFunctions (SpecialGroup S) →ₗ[ℂ] ℂ))
    {u : Position C S s z} {x : T.A} {Y : Action (SpecialGroup S)} (p : Piece u x Y)
    (a : CasselmanWallach d (operators (pull u.group.toMonoidHom (T.rep s z x)))) :
    Y ∈ (onKernel d τ).cw := by
  have hl : Function.LeftInverse p.project p.embed := p.left
  exact (onKernel_iff τ Y).mpr ⟨pull u.group.toMonoidHom (T.rep s z x), a, p.embed,
    p.embedding, hl.isClosedEmbedding p.project.continuous p.embed.continuous⟩

/-- The native smoothness test for an action specified in the full atlas. -/
theorem inChart_iff {B : GoodTower.Atlas T} {u : Position C S s z}
    (m : ∀ X, X ∈ (B s z).cw ↔ CasselmanWallach d (operators (pull u.group.toMonoidHom X)))
    (Y : Action S.G) :
    inChart u Y ∈ (B s z).cw ↔ CasselmanWallach d (operators Y) := by
  have h : pull u.group.toMonoidHom (inChart u Y) = Y := GoodCoinvariant.undo_chart u.group.symm Y
  rw [m, h]

/-- Full native stages, including the genuine and quaternionic cases,
need just the forward atlas test when closure is already known. -/
theorem finite_of_inChart {B : GoodTower.Atlas T} {u : Position C S s z}
    (m : ∀ X, X ∈ (B s z).cw ↔ CasselmanWallach d (operators (pull u.group.toMonoidHom X)))
    {F : CharacterSpace S.G} (c : FinePure.Category F)
    (cw : ∀ X ∈ F.cw, inChart u X ∈ (B s z).cw) :
    F.category.FiniteLength := by
  intro X x
  obtain ⟨l, r⟩ := ((inChart_iff m X).mp (cw X x)).chains
  exact length_of_chains c x l r

/-- For a special action the existing extension test is precisely the
native smoothness condition on its actual induction. -/
theorem extension_iff {B : GoodTower.Atlas T} {u : Position C S s z}
    (m : ∀ X, X ∈ (B s z).cw ↔ CasselmanWallach d (operators (pull u.group.toMonoidHom X)))
    (Y : Action (SpecialGroup S)) :
    extension u Y ∈ (B s z).cw ↔
      CasselmanWallach d (operators (induced (determinant S).val Y)) :=
  inChart_iff m _

/-- The three ordinary rows in the order B, C, D use ambient stages B, D, D. -/
theorem ordinary_stage {xs : DualPart}
    (u : Position C S (BadGroup.kind s) (BadGroup.sign xs s)) (hs : s = .B ∨ s = .C ∨ s = .D) :
    S.sig.kind = .B ∨ S.sig.kind = .D := by
  rw [u.kind]
  rcases hs with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr rfl
  · exact .inr rfl

/-- Apply precisely the membership test used in FineCW.ordinary. -/
theorem finite_of_ordinary {xs : DualPart} {B : GoodTower.Atlas T}
    {u : Position C S (BadGroup.kind s) (BadGroup.sign xs s)}
    (hs : s = .B ∨ s = .C ∨ s = .D)
    (m : ∀ X, X ∈ (B _ _).cw ↔ CasselmanWallach d (operators (pull u.group.toMonoidHom X)))
    (c : FinePure.Category A) (cw : ∀ X ∈ A.cw, extension u X ∈ (B _ _).cw) :
    A.category.FiniteLength :=
  finite_of_special (d := d) (ordinary_stage u hs) c (fun X x ↦ (extension_iff m X).mp (cw X x))

end BMSZ.Theory.CharacterSpace

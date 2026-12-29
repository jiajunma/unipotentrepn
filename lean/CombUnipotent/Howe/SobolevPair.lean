import CombUnipotent.Howe.SobolevInverse
import CombUnipotent.Analysis.NativeRallisSource

/-!
# The smooth pairing used for doubled tests

The two prescribed actions have the compact Sobolev topology for
the same Hilbert realization of their pairing. Genuineness is
needed only when making the input for the doubled test.
-/

noncomputable section
namespace BMSZ.Howe.Sobolev
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open scoped Classical InnerProductSpace ComplexConjugate
open Theory Theory.InducedUnitary Theory.WavefrontRow.Incidence
open Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Analysis.OpenCell.Closure Theory.GoodIntegral.Directional

variable {A : ClassicalGroup} {d : A.CoverData} {E V : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (V →L[ℂ] V)} {J : Pairing E V}
  (a : Contragredient d π σ J) {H : Form E} (u : UnitaryForm (fun g ↦ π g) H)

variable (j : UnitaryForm.Space H) (e : V →L⋆[ℂ] E)
  (he : Function.Bijective e) (hp : ∀ x y, J x y = H (e y) x)
  (hi : ∀ g y, e (σ g y) = π g (e y))

def oppositeEmbedding : V →L⋆[ℂ] j.H :=
  (embedding j u).comp e

omit [IsUniformAddGroup V] in
include he in
theorem opposite_injective : Function.Injective (oppositeEmbedding u j e) :=
  (embedding_injective j u).comp he.1

omit [IsUniformAddGroup V] in
include he in
theorem opposite_dense : DenseRange (oppositeEmbedding u j e) := by
  have h : Set.range (oppositeEmbedding u j e) = Set.range j.embed := by
    ext z
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨e y,rfl⟩
    rintro ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := he.2 x
    exact ⟨y,rfl⟩
  intro z
  rw [h]
  exact j.dense z

include a he hp hi in
theorem opposite_topology :
    SmoothTopology (⇑σ ∘ A.native.K.subtype) {p | Direction p}
      (normD (oppositeEmbedding u j e)) := by
  have v := reverse_unitary a u e he hp hi
  have h : normD (oppositeEmbedding u j e) = normA (embedding v.space v) := by
    ext y
    exact (reverse_norm e hp j v.space y).symm
  rw [h]
  exact compact_topology a.right v.space v

include a he hp hi in
theorem opposite_words :
    WithSeminorms (wordFamily (⇑σ ∘ A.native.K.subtype) {p | Direction p}
      (normD (oppositeEmbedding u j e))) := by
  have := a.right.poly
  exact word_topology (q := normD (oppositeEmbedding u j e)) (oppositeEmbedding u j e).continuous.norm
    (opposite_topology a u j e he hp hi)

variable (hg : Genuine A.native.defining π)

def smoothPair (a : Contragredient d π σ J) (u : UnitaryForm (fun g ↦ π g) H)
    (j : UnitaryForm.Space H) (hg : Genuine A.native.defining π) : SmoothPair A π σ J := by
  let e := (inverse_realization a u).choose
  have he : Function.Bijective e := (inverse_realization a u).choose_spec.1
  have hp : ∀ x y, J x y = H (e y) x := (inverse_realization a u).choose_spec.2.1
  have hi : ∀ g y, e (σ g y) = π g (e y) := (inverse_realization a u).choose_spec.2.2
  exact {
    genuine := hg
    paired := a.pairing
    strong := a.left.strong
    dualStrong := a.right.strong
    moderate := a.left.growth
    dualModerate := a.right.growth
    admissible := a.right.admissible
    weak := weak_directions a.left
    dualWeak := weak_directions a.right
    Q := j.H
    j := embedding j u
    v := oppositeEmbedding u j e
    form := fun x y ↦ (hp x y).trans (j.pair _ _).symm
    injective := embedding_injective j u
    dualInjective := opposite_injective u j e he
    dense := j.dense
    dualDense := opposite_dense u j e he
    isometry := fun k ↦ embedding_unitary j u _
    smooth := compact_topology a.left j u
    dualSmooth := opposite_topology a u j e he hp hi }

theorem smoothPair_source (x : E) : (smoothPair a u j hg).j x = j.embed x := rfl

include a u hg in
theorem has_smoothPair : Nonempty (SmoothPair A π σ J) := ⟨smoothPair a u u.space hg⟩

end BMSZ.Howe.Sobolev

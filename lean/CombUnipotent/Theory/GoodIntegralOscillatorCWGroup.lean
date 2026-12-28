import CombUnipotent.Theory.GoodIntegralOscillatorCWImageList

/-! # Strong continuity on the full ambient group -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
open Directional

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem word_map (i : H →* G) (hi : Continuous i) {p : V → H}
    (hp : Extension.Product {d | Direction d} p) :
    Extension.Product {d | Direction d} (i ∘ p) := by
  induction hp with
  | unit =>
    simp only [Function.comp_def,map_one]
    exact .unit
  | step _ hd _ a ih =>
    simp only [Function.comp_def,map_mul]
    exact ih.step (Direction.map i hi hd) (Direction.map i hi hd) a

theorem word_mul {p q : V → G} (hp : Extension.Product {d | Direction d} p)
    (hq : Extension.Product {d | Direction d} q) :
    Extension.Product {d | Direction d} (fun x ↦ p x * q x) := by
  induction hq with
  | unit => simpa using hp
  | step _ hd _ a ih =>
    simp only [← mul_assoc]
    exact ih.step hd hd a

theorem scalar_strong {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
    {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
    {ψ : u.frame.native.large →* ℂ} {L : Sections R}
    (S : ScalarSection u ψ L) (hψ : Continuous ψ) (x : L.X) :
    Continuous fun g ↦ L.τ g x := by
  obtain ⟨C,hC⟩ := compact_exists (u := u)
  obtain ⟨m⟩ := native_multiplication u
  have hv := ((joint_action S C m hψ hC).compact S).lines
  have : BaireSpace L.X := frechet_baire _
  have hw := word_mul (word_map u.frame.native.large.subtype continuous_subtypeVal m.parabolic)
    (word_map R.native.K.subtype continuous_subtypeVal m.compact)
  obtain ⟨M,hM⟩ := compact_from_matrix m.cont hw m.frame
  exact Relation.strong L.τ hv M hM x

theorem strong {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {π : R.G →* (E →L[ℂ] E)}
    (h : ModuleOf R π) (x : E) : Continuous fun g ↦ π g x := by
  induction h with
  | lift d p => exact trivial_strong d.ambient x
  | scalar b n c =>
    rcases c with rfl|rfl
    · exact scalar_strong b n.continuous x
    exact scalar_strong b (n.continuous.comp continuous_inv) x
  | twist χ _ ih => exact χ.cont.smul (ih x)
  | indexed _ ih => exact continuous_pi fun i ↦ ih i (x i)
  | pair _ _ ih jh => exact (ih x.1).prodMk (jh x.2)
  | sub _ _ _ _ ih => exact (ih x.val).subtype_mk _

theorem Object.strong (h : Object R A) (x : A.V) :
    Continuous fun g ↦ A.act g x := by
  induction h with
  | base _ ha => exact Images.strong ha x
  | sub _ _ _ _ ih => exact (ih x.val).subtype_mk _
  | @quotient A _ N _ _ ih =>
    obtain ⟨y,rfl⟩ := N.mkQ_surjective x
    exact N.continuous_mkQ.comp (ih y)

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral

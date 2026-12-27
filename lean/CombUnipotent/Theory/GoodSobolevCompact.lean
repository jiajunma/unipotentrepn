import CombUnipotent.Theory.GoodSobolevOrbit

/-! # Derivatives on the actual compact subgroup and on its Hilbert globalization -/

noncomputable section

namespace BMSZ.Theory.GoodSobolev
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Analysis.OpenCell Analysis.OpenCell.Closure Analysis.OpenCell.Compact
open Filter Topology
open scoped InnerProductSpace

variable {A : Stage} {X : Smooth A} {d : ℝ → A.native.K} (hd : Direction d)
  {D : X.E →L[ℂ] X.E} (b : Witness X)

def translated (X : Smooth A) (d : ℝ → A.native.K) := fun t ↦ X.π (d t)

def unitary (b : Witness X) (d : ℝ → A.native.K) (t : ℝ) (y : b.form.space.H) :=
  (b.form.bridge X.strong).act (d t) y

def Generator (X : Smooth A) (d : ℝ → A.native.K) (D : X.E →L[ℂ] X.E) : Prop :=
  ∀ x, Tendsto (delta (fun t ↦ translated X d t x)) atTop (𝓝 (D x))

include hd

theorem ambient : Direction (A.native.K.subtype ∘ d) :=
  ⟨continuous_subtypeVal.comp hd.cont,by rw [Function.comp_apply,hd.zero,map_one],
    fun s t ↦ by simp only [Function.comp_apply,hd.add,map_mul]⟩

theorem continuous (x : X.E) : Continuous fun t ↦ translated X d t x :=
  (X.strong x).comp (ambient hd).cont

theorem zero (x : X.E) : translated X d 0 x = x := by
  rw [translated,hd.zero,Subgroup.coe_one,map_one]; rfl

theorem add (s t : ℝ) (x : X.E) :
    translated X d (s+t) x = translated X d s (translated X d t x) := by
  simp only [translated,hd.add,Subgroup.coe_mul,map_mul]; rfl

theorem adjoint (t : ℝ) (x : X.E) (y : b.form.space.H) :
    ⟪Bar.inclusion b x,unitary b d t y⟫_ℂ =
      ⟪Bar.inclusion b (translated X d (-t) x),y⟫_ℂ := by
  let B := b.form.bridge X.strong
  have ht : B.act (d t) (B.embed (X.π (d (-t)) x)) = B.embed x := by
    rw [B.act_eq]
    change B.embed (X.π (d t) (X.π (d (-t)) x)) = _
    rw [show X.π (d t) (X.π (d (-t)) x) = x from
      (add hd t (-t) x).symm.trans (by rw [add_neg_cancel,zero hd])]
  exact (congrArg (fun v ↦ inner ℂ v (B.act (d t) y)) ht.symm).trans
    ((B.act (d t)).inner_map_map _ _)

theorem derivative (hc : @CompleteSpace X.E (IsTopologicalAddGroup.rightUniformSpace _))
    (he : Bar.Exponentials A) : ∃ T, Generator X d T := by
  let : UniformSpace X.E := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup X.E := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace X.E := hc
  exact (Bar.weak_on X he _ (ambient hd)).derivative

theorem initial (he : Bar.Exponentials A) (hg : Generator X d D) (x : X.E)
    (L : X.E →L[ℂ] ℂ) :
    HasDerivAt (fun t ↦ L (translated X d t x)) (L (D x)) 0 := by
  let : UniformSpace X.E := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup X.E := isUniformAddGroup_of_addCommGroup
  have h := direction_derivative (σ := X.π)
    (ambient hd) (Bar.weak_on X he _ (ambient hd)) hg x L 0
  rw [(ambient hd).zero,map_one] at h
  exact h

end BMSZ.Theory.GoodSobolev

import CombUnipotent.Annihilator.Coherent

/-! # The finite tuples of images of the positive roots -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots

open Module
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

def rootTuples : Set (R.positive → B.Weight) :=
  Set.range fun w : R.weyl => fun a : R.positive => w.val a.val

theorem finite_rootTuples
    (h : ∀ (w : R.weyl) (a : R.positive),
      w.val a.val ∈ R.positive ∨ -w.val a.val ∈ R.positive) :
    Finite R.rootTuples := by
  let S : Finset B.Weight := R.positive ∪ R.positive.image Neg.neg
  have mem (t : R.rootTuples) (a : R.positive) : t.val a ∈ S := by
    obtain ⟨w, hw⟩ := t.prop
    rw [← hw]
    apply Finset.mem_union.mpr
    rcases h w a with ha | ha
    · exact Or.inl ha
    · exact Or.inr (Finset.mem_image.mpr ⟨-w.val a.val, ha, neg_neg _⟩)
  -- Each tuple is determined by its coordinates in the finite set of signed roots.
  let f : R.rootTuples → (R.positive → S) :=
    fun t a => ⟨t.val a, mem t a⟩
  apply Finite.of_injective f
  intro t u htu
  apply Subtype.ext
  funext a
  exact congrArg Subtype.val (congrFun htu a)

theorem tuple_reflection (a : R.positive) :
    ∃ p : Equiv.Perm R.rootTuples, ∀ t : R.rootTuples, (p t).val a = -t.val a := by
  let s : (R.positive → B.Weight) → (R.positive → B.Weight) :=
    fun t b => t b - b.val (R.coroot a.val) • t a
  -- Right multiplication by the reflection acts by this coordinate formula.
  have image_formula (w : R.weyl) :
      s (fun b : R.positive => w.val b.val) =
        fun b : R.positive => (w * R.reflection a).val b.val := by
    funext b
    change w.val b.val - b.val (R.coroot a.val) • w.val a.val =
      w.val (R.reflect a b.val)
    rw [R.reflect_apply, map_sub, map_smul]
  have preserves (t : R.rootTuples) : s t.val ∈ R.rootTuples := by
    obtain ⟨w, hw⟩ := t.prop
    rw [← hw]
    exact ⟨w * R.reflection a, (image_formula w).symm⟩
  have at_a (t : R.positive → B.Weight) : s t a = -t a := by
    change t a - a.val (R.coroot a.val) • t a = -t a
    rw [R.pair _ a.prop, two_smul]
    abel
  let p : R.rootTuples → R.rootTuples := fun t => ⟨s t.val, preserves t⟩
  have invol : Function.Involutive p := by
    intro t
    apply Subtype.ext
    funext b
    change s t.val b - b.val (R.coroot a.val) • s t.val a = t.val b
    rw [at_a, smul_neg]
    change t.val b - b.val (R.coroot a.val) • t.val a -
      -(b.val (R.coroot a.val) • t.val a) = t.val b
    abel
  exact ⟨⟨p, p, invol, invol⟩, fun t => at_a t.val⟩

end BMSZ.Counting.Continuation.AV.Flag.Roots

end

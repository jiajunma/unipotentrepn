import CombUnipotent.Homogeneous.PaintSignature

/-! # Lemma 10.10 for the entire set of actual extended paintings -/

noncomputable section
namespace BMSZ.Homogeneous
open Orbit Orbit.MYD _root_.ILS Analysis.SectionTen
open InductionStep _root_.ACResult _root_.Quaternionic DualPart
open scoped Classical

variable {xs : DualPart} {x : ℕ} {γ : RootType} {τ : PBP} {w : PPSet} {b : Analysis.Kind}

theorem root_dual (b : Analysis.Kind) :
    Counting.root b.dual = (Counting.root b).dualDescent := by cases b <;> rfl

theorem paint_tail_size (p : Paint (x :: xs)) :
    p.tail.sign.1 + p.tail.sign.2 =
      orbitDim (orbitDescent (x :: xs) (Counting.root p.kind))
        (Counting.root p.kind).dualDescent := by
  rw [paint_dimension,paintShape,p.dual,root_dual]
  exact (bvCols_spec (paint_input p).tail).dimension

theorem paint_descent (p : Paint (x :: xs)) :
    momentDescent (paintShape p) (p.tail.sign.1+p.tail.sign.2) = paintShape p.tail := by
  rw [paint_tail_size,paintShape,paintShape,p.dual,root_dual]
  exact (bv_moment_descent (paint_input p)).2

theorem unbalanced_first (h : OrbitInput (x :: xs) .C) (t : ExtC (x :: xs)) :
    balancedHead (x :: xs) = false := by
  have hq := (nonempty_C h).1.mp ⟨t⟩
  have he := hq 0
  simp only [DualPart.row,h.regular,RootType.pairStart] at he
  cases xs with
  | nil => rfl
  | cons y ys =>
    have := h.head_pos
    simp [balancedHead]
    intro hu
    subst y
    simp at he
    omega

theorem paint_good (p : Paint (x :: xs)) :
    Orbit.Good p.kind (paintShape p) (p.tail.sign.1 + p.tail.sign.2) := by
  rw [paint_tail_size,paintShape]
  have ht := paint_input p
  cases p with
  | plain τ w h hτ =>
    have he : ordinary (Counting.root (ordinary τ.γ)) = ordinary τ.γ := by cases τ.γ <;> rfl
    have hg := good_bv ht (by simp)
    rw [Paint.kind,he] at hg
    exact hg
  | symp h t =>
    have hg := bv_good_quaternionic h (.inl rfl) (fun _ ↦ unbalanced_first h t)
    exact ⟨hg.1,hg.2⟩
  | orth h _ =>
    have hg := bv_good_quaternionic h (.inr rfl) (by simp)
    exact ⟨hg.1,hg.2⟩

end BMSZ.Homogeneous

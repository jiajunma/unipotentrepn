import CombUnipotent.Howe.HarishLeft
import CombUnipotent.Howe.SignedSquares
import CombUnipotent.Howe.JointNormalization

/-! # The opposite nilradical on the original matrix flag -/

noncomputable section
namespace BMSZ.Theory.Paper.JAMS.Family
open Module Matrix BMSZ.Counting.Continuation.AV
open BMSZ.Howe.JointTest AdjointSpace UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {f : Family} {n : ℕ}

theorem negative_strict (a : (matrixRoots f n).positive) :
    Lower ((matrixRoots f n).negative a).val := by
  let x : f.Lie n := (matrixRoots f n).negative a
  have hx := (matrixRoots f n).negative_root a
  have hd : (matrixFlag f n).HasRoot a.val (dagger x) := by
    have h := dagger_eigen (x := x) (α := -a.val) hx.2
    refine ⟨root_dagger_nonzero hx.1,fun H ↦ ?_⟩
    exact (h H).trans (congrArg (fun μ : (matrixFlag f n).Weight ↦ μ H • dagger x)
      (neg_neg a.val))
  have hb := (matrixRoots f n).positive_in_borel a (Flag.in_generalized hd)
  change Lower x.val
  intro i j hij
  rcases hij.eq_or_lt with e|h
  · subst j
    by_contra h
    have ha := weight_of_entry (x := x) (α := -a.val) hx.2 h
    rw [entryWeight_zero] at ha
    exact ((matrixRoots f n).complete _ |>.mp a.prop).1 (neg_eq_zero.mp ha)
  have he : x.valᴴ j i = 0 := (upper_iff_entries _).mp hb j i h
  simpa only [Matrix.conjTranspose_apply,star_eq_zero] using he

theorem lower_span_iff (x : f.Lie n) :
    x ∈ Submodule.span ℂ (Set.range (matrixRoots f n).negative) ↔ Lower x.val := by
  have hl (y : f.Lie n) (hy : y ∈ Submodule.span ℂ (Set.range (matrixRoots f n).negative)) :
      Lower y.val := by
    induction hy using Submodule.span_induction with
    | mem _ hu =>
      obtain ⟨a,rfl⟩ := hu
      exact negative_strict a
    | zero => exact fun _ _ _ ↦ rfl
    | add u v _ _ h k =>
      intro i j hij
      change u.val i j + v.val i j = 0
      rw [h i j hij,k i j hij,add_zero]
    | smul c u _ h =>
      intro i j hij
      change c * u.val i j = 0
      rw [h i j hij,mul_zero]
  refine ⟨hl x,fun hx ↦ ?_⟩
  have h : x ∈ (matrixFlag f n).b.toSubmodule ⊔
      Submodule.span ℂ (Set.range (matrixRoots f n).negative) := by
    rw [(matrixRoots f n).triangular_span]
    exact Submodule.mem_top (x := (show (matrixData f n).L from x))
  obtain ⟨u,hu,v,hv,he⟩ := (Submodule.mem_sup (M := (matrixData f n).L)).mp h
  change f.Lie n at u v
  have hz : (u : f.Lie n) = 0 := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    rcases lt_or_ge j i with h|h
    · exact (upper_iff_entries _).mp hu i j h
    have e : u.val i j + v.val i j = x.val i j := congrArg (fun w : f.Lie n ↦ w.val i j) he
    rwa [hl v hv i j h,add_zero,hx i j h] at e
  have e : (v : f.Lie n) = x :=
    (zero_add (v : f.Lie n)).symm.trans ((congrArg (· + (v : f.Lie n)) hz.symm).trans he)
  rw [← e]
  exact hv

end BMSZ.Theory.Paper.JAMS.Family

import CombUnipotent.Homogeneous.PaintingDescentInput

/-! # The full descent of a painting, including both zero-dimensional orthogonal types -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {xs ys : DualPart}
  {b k : Analysis.Kind} {x : ℕ}

open Orbit.MYD _root_.ILS InductionStep _root_.ACResult

variable {p : Paint xs} {t : Paint (x :: xs)}

open Counting Construction DualPart

variable (hb : Realizes C b) (hi : OrbitInput xs (Counting.root b))
  (hk : p.kind = b) (hs : C.gradingSignature = p.sign)
  {e : Fin 2} (he : e.val < twists xs b)

open _root_.Quaternionic
variable {τ : PBP} {w : PPSet} (hτ : OrbitInput xs τ.γ) (ht : (τ,w) ∈ extended xs τ.γ)

def descendStarC : {ys : DualPart} → OrbitInput ys .C → ExtC ys → ExtD (orbitDescent ys .C)
  | [], h, _ => False.elim (by have := h.length_C rfl; simp at this)
  | _ :: _, h, t => Star.descendC' h t

/-- Equation (3.10) determines the target partition even if the source is empty. -/
def descendedPaint (p : Paint xs) : Paint (orbitDescent xs (Counting.root p.kind)) :=
  match p with
  | .plain τ w h ht => .plain τ.descended (w.descend τ.γ) (descended_valid h)
      (descended_member h ht)
  | .symp h t => .orth h.descent (descendStarC h t)
  | .orth h t => .symp h.descent (prop_10_8_Dstar h t)

theorem descendedPaint_kind (p : Paint xs) :
    (descendedPaint p).kind = p.kind.dual := by
  cases p with
  | plain τ w h ht =>
    exact (descent_labels (dp := xs) (Ordinary.descent_type τ.isDescent_descended)).1
  | symp | orth => rfl

theorem descendedPaint_tail (t : Paint (x :: xs)) :
    descendedPaint t = t.tail := by
  cases t <;> rfl

theorem descendedPaint_ordinary :
    (descendedPaint (.plain τ w hτ ht)).sign = τ.descended.signature := rfl

theorem descendedPaint_star (h : OrbitInput xs .D) (u : ExtD xs) :
    (descendedPaint (.orth h u)).sign = (prop_10_8_Dstar h u).2.sign := rfl

theorem descendedPaint_empty_star (h : OrbitInput [] .D) (u : ExtD []) :
    (descendedPaint (.orth h u)).sign = (0,0) := by
  let v : ExtC [1] := prop_10_8_Dstar h u
  let hi : OrbitInput [1] .C := h.descent
  have hv : (singleCut hi v).val < 1 := (singleCut hi v).isLt
  exact (singleCut_sign hi v).trans (by rw [show (singleCut hi v).val = 0 by omega])

end BMSZ.Homogeneous

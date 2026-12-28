import CombUnipotent.Theory.GoodIntegralRadii

/-! # One tuple of oscillator vectors for all finite radii -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open GoodAbsolute
open Filter Topology

variable {xs : DualPart} {n : ℕ}

variable (M : LiftPlan)

def finiteNext (p : Paint (n :: xs)) (F : List ℝ → (M.obj p.tail).G → ℂ)
    (y v : Model (M.next p).l) : List ℝ → (M.obj p).G → ℂ
  | [] => 0
  | r :: rs => finiteRow M p (F rs) y v r

/-- The zero value on an empty radius list in a positive length step
is never used on lists of the prescribed length. -/
inductive Process : {ys : DualPart} → (p : Paint ys) →
    (M.rep p).E → (M.rep p).E → (List ℝ → (M.obj p).G → ℂ) → Prop
  | initial (p : Paint []) (x u : (M.rep p).E) :
      Process p x u (fun _ g ↦
        let L := (M.seed p).choose_spec.2.choose
        L.character.val g * L.coord u * conj (L.coord x))
  | next {ys : DualPart} {m : ℕ} (p : Paint (m :: ys))
      {x u : (M.rep p.tail).E} (y v : Model (M.next p).l)
      {F : List ℝ → (M.obj p.tail).G → ℂ} (recursion : Process p.tail x u F) :
      Process p (vector (M.next p) x y) (vector (M.next p) u v)
        (finiteNext M p F y v)

variable {M} {p : Paint xs} {x u : (M.rep p).E} {f : (M.obj p).G → ℂ}
    {F : List ℝ → (M.obj p).G → ℂ}

theorem Expansion.process (h : Expansion M p x u f) : ∃ F, Process M p x u F := by
  induction h with
  | initial q x u => exact ⟨_,.initial q x u⟩
  | next q y v _ _ ih =>
    obtain ⟨F,hF⟩ := ih
    exact ⟨_,.next q y v hF⟩

theorem Process.continuous (h : Process M p x u F) (rs : List ℝ) : Continuous (F rs) := by
  induction h generalizing rs with
  | initial q x u =>
    simpa only [scalar] using coefficient_continuous (chain M q) x u
  | next q y v _ ih =>
    cases rs with
    | nil => exact continuous_const
    | cons r rs => exact finite_continuous _ _ _ _ _ r (ih rs)

end BMSZ.Theory.GoodIntegral

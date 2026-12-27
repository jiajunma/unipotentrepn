import CombUnipotent.Theory.GoodParameterParity

/-! # The valid orbit, group and signature attached to every painting -/

noncomputable section

namespace BMSZ.Theory.GoodParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower
open GoodCoinvariant Analysis.SectionTen.Moment.Cycle.Stabilizer
open FamilyBounds

open Orbit.SYD Orbit.MYD _root_.Quaternionic

variable {xs : DualPart}

theorem paintedInput (p : Paint xs) : OrbitInput xs (root p.kind) := by
  cases p with
  | plain τ w h _ =>
    refine h.of_ordinary ?_
    change ordinary τ.γ = ordinary (root (ordinary τ.γ))
    cases τ.γ <;> rfl
  | symp h _ | orth h _ => exact h

theorem paintedForm (p : Paint xs) : Counting.Form xs p.kind p.sign := by
  cases p with
  | plain τ w h ht =>
    change Counting.Form xs (ordinary τ.γ) τ.signature
    constructor
    · refine (extended_dimension h ht).trans ?_
      cases τ.γ <;> rfl
    · have e := τ.signature_balanced
      cases ht : τ.γ <;> simp [ht,ordinary,RowOK,oddFree,quaternionic] at e ⊢ <;> exact e
  | symp h t =>
    change Counting.Form xs .Cstar t.2.sign
    rw [← (fixed_C h).signature t]
    constructor
    · rw [sig_total,((fixed_C h).valid t).2.size (bvCols_spec h).sorted]
      exact (bvCols_spec h).dimension
    · exact ((fixed_C h).valid t).1.signature
  | orth h t =>
    change Counting.Form xs .Dstar t.2.signature
    rw [← (fixed_D h).signature t]
    constructor
    · rw [sig_total,((fixed_D h).valid t).2.size (bvCols_spec h).sorted]
      exact (bvCols_spec h).dimension
    · exact ((fixed_D h).valid t).1.signature

/-- The chart is indexed independently of any individual painting. -/
structure Parameter where
  xs : DualPart
  s : Kind
  z : Signs
  orbit : OrbitInput xs (root s)
  form : Counting.Form xs s z

def parameter (p : Paint xs) : Parameter :=
  ⟨xs,p.kind,p.sign,paintedInput p,paintedForm p⟩

namespace Parameter
variable (k : Parameter)

theorem ext {k l : Parameter} (hr : k.xs = l.xs) (hs : k.s = l.s) (hz : k.z = l.z) : k = l := by
  cases k
  cases l
  simp_all

def Valid (s : Kind) (z : Signs) : Prop :=
  ∃ xs : DualPart, OrbitInput xs (root s) ∧ Counting.Form xs s z

theorem valid : Valid k.s k.z := ⟨_,k.orbit,k.form⟩

theorem dimension : ((k.z.1 + k.z.2 : ℕ) : ℝ) = k.xs.sum + k.s.shift := by
  rw [k.form.dimension]
  have h := k.orbit.dualOrbit.size
  cases e : k.s <;> simp only [e,root,orbitDim,Kind.shift] at h ⊢ <;>
    norm_num at h ⊢ <;> rw [Nat.cast_sub (by omega)] <;> norm_num [sub_eq_add_neg]

theorem rank : (Center.point (Neutral.values k.xs)).length = (k.z.1 + k.z.2)/2 := by
  rw [Center.point,List.length_map,Neutral.values_length,k.form.dimension]
  have h := k.orbit.dualOrbit.size
  cases e : k.s <;> simp [e,root,orbitDim] at h ⊢ <;> omega

end Parameter

end BMSZ.Theory.GoodParameter

import CombUnipotent.Theory.SiegelResidualOnto

/-! # The upper injection into the single actual principal factor -/

noncomputable section

namespace BMSZ.Theory.SiegelResidual
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open SiegelFrobenius MeasureTheory

attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
open Diagonal.Forms StarExact.IntegralTests
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} (P : F.SiegelFactors) (Z : F.Residue (Lower xs))

theorem singleton (hs : s = .Cstar) : Subsingleton (Characters s) := by
  subst s
  simp only [Characters,reduceCtorEq,or_self,↓reduceIte]
  infer_instance

def firstMap : Space P →L[ℂ] (factor P).X :=
  ContinuousLinearMap.proj (first s)

theorem first_injective (hs : s = .Cstar) : Function.Injective (firstMap P) := by
  have := singleton hs
  intro x y h
  funext j
  obtain rfl : j = first s := Subsingleton.elim ..
  exact h

variable (u : ∀ i, Copy P i)
def upper := (firstMap P).comp (joint P u)

theorem upper_injective (hs : s = .Cstar) (hc : ClosedSum P) (ha : Separate P) :
    Function.Injective (upper P u) :=
  (first_injective P hs).comp (SiegelFrobenius.injective P u (closed_of_sum P hc) ha)

theorem upper_equivariant (g : R.G) (v) :
    upper P u (piAct F.action g v) = (factor P).τ g (upper P u v) :=
  congrFun (compatible P u g v) (first s)

def ClosedUpper : Prop := ClosedImages (piAct F.action) (factor P).τ

theorem closed_upper (hc : ClosedSum P) : ClosedUpper P := by
  intro f hf
  let t := ContinuousLinearMap.single ℂ (fun r ↦ (P.series r).X) (first s)
  have ht (g) (x : (factor P).X) : t ((factor P).τ g x) = act P g (t x) := by
    funext i
    change Pi.single (M := fun r ↦ (P.series r).X) (first s) ((factor P).τ g x) i =
      (P.series i).τ g (Pi.single (M := fun r ↦ (P.series r).X) (first s) x i)
    by_cases he : i = first s
    · subst i
      rw [Pi.single_eq_same,Pi.single_eq_same]
    rw [Pi.single_eq_of_ne he,Pi.single_eq_of_ne he,map_zero]
  have he (g x) : (t.comp f) (piAct F.action g x) = act P g (t.comp f x) := by
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hf,ht]
  have hti : Function.Injective t := by
    intro x y h
    have he' := congrFun h (first s)
    change Pi.single (M := fun r ↦ (P.series r).X) (first s) x (first s) =
      Pi.single (M := fun r ↦ (P.series r).X) (first s) y (first s) at he'
    rwa [Pi.single_eq_same,Pi.single_eq_same] at he'
  have he' : Set.range f = t ⁻¹' ((t.comp f).range : Set (Space P)) := by
    ext x
    exact ⟨fun ⟨y,hy⟩ ↦ ⟨y,congrArg t hy⟩,fun ⟨y,hy⟩ ↦ ⟨y,hti hy⟩⟩
  rw [he']
  exact (hc _ he).preimage t.continuous

end BMSZ.Theory.SiegelResidual

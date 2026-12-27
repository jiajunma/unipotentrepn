import CombUnipotent.Analysis.IntegralCompactUntwist
import CombUnipotent.Analysis.IntegralComparePower

/-! # Compact actions on terms and whole associated graded modules -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.PolynomialImage
open Module
open scoped Classical

open MeasureTheory MvPolynomial QuotientDual
open scoped ComplexConjugate

open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit OrbitFibre
variable {V G K : Type*} [AddCommGroup V] [Module ℂ V] [Group G] [Group K]
  {Q : ClassicalSpace V} {s : PolarOrbit.Cover G Q} {ρ : K →* G}
variable {U H I : Type*} [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [Group H] [Fintype I] {t : H →* (U →L[ℂ] U)} {P : Paths V H I} {i : K →* H}
  {F : Layers V U}
  (hF : Layers.Good P i t F)

def onTerm (hF : Layers.Good P i t F) (n : ℕ) : K →* Module.End ℂ (F.space n) where
  toFun k := (t (i k)).toLinearMap.restrict (hF.stable n k)
  map_one' := LinearMap.ext (fun x ↦ Subtype.ext (by
    change t (i 1) x.val = x.val
    rw [map_one,hF.one]))
  map_mul' k l := LinearMap.ext (fun x ↦ Subtype.ext (by
    change t (i (k*l)) x.val = t (i k) (t (i l) x.val)
    rw [map_mul,hF.mul]))

def onAll (hF : Layers.Good P i t F) : K →* Module.End ℂ F.Gr where
  toFun := hF.graded
  map_one' := LinearMap.ext hF.compact_one
  map_mul' k l := LinearMap.ext (hF.compact_mul k l)

theorem on_term (n : ℕ) (x : F.space n) (k : K) :
    F.term n (onTerm hF n k x) = onAll hF k (F.term n x) := by
  apply congrArg F.lower.mkQ
  apply Subtype.ext
  funext m
  change (if m = n then t (i k) x.val else 0) = t (i k) (if m = n then x.val else 0)
  split <;> simp

theorem scaled_term (n : ℕ) (x : F.space n) (χ : K →* ℂ) (k : K) :
    F.term n (scaled χ (onTerm hF n) k x) = scaled χ (onAll hF) k (F.term n x) := by
  rw [scaled_apply,map_smul,on_term,scaled_apply]

def Factors (s : PolarOrbit.Cover G Q) (ρ : K →* G) (i : K →* H)
    (t : H →* (U →L[ℂ] U)) :=
  ∀ k l, s.rep (ρ k) = s.rep (ρ l) → ∀ x, FiniteOrbit i t x →
    s.vacuum (ρ k) • t (i k) x = s.vacuum (ρ l) • t (i l) x

end BMSZ.Analysis.SectionTen.Moment.PolynomialImage

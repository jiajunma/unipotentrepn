import CombUnipotent.Theory.FineAverage

/-! # Haar averaging gives an equivariant lift through every such quotient -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open MeasureTheory Module
open UnitaryLift (ShortExact)
namespace FineExterior
variable {G K J : Type} [Group G] [Group K] {i : K →* G}
  {T : Action K} {U X Y : Action G}
open Analysis.OpenCell.Frechet

variable {f : T.V →L[ℂ] X.V} {a : T.V →ₗ[ℂ] X.V}

theorem shift (i : K →* G) (T : Action K) (X : Action G) (f : T.V →L[ℂ] X.V)
    (x : T.V) (g k : K) :
    shifted (X := X) (T := T) i f (T.act g x) (g*k) =
      X.act (i g) (shifted (T := T) (X := X) i f x k) := by
  have h : T.act (g*k)⁻¹ (T.act g x) = T.act k⁻¹ x := by
    change (T.act (g*k)⁻¹ * T.act g) x = _
    rw [← map_mul,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
  unfold shifted
  rw [h,map_mul,map_mul]
  rfl

variable [MeasurableSpace K] (dk : Measure K)
variable (ha : ∀ x, Represents dk (shifted (T := T) (X := X) i f x) (a x))

include ha in
theorem intertwines [MeasurableMul K] [dk.IsMulLeftInvariant] (poly : PolynormableSpace ℂ X.V) (k : K) (x : T.V) :
    a (T.act k x) = X.act (i k) (a x) := by
  apply (ha (T.act k x)).unique
  intro L
  refine ⟨(ha _ L).1,?_⟩
  let g : X.V →L[ℂ] X.V := ⟨X.act (i k),X.cont _⟩
  rw [← integral_mul_left_eq_self
    (fun l ↦ L (shifted (T := T) (X := X) i f (T.act k x) l)) k]
  simp_rw [shift]
  exact (ha x (L.comp g)).2

include ha in
theorem sameProjection [IsProbabilityMeasure dk] (e : ShortExact U X Y) (hy : PolynormableSpace ℂ Y.V)
    (u : Hom i T Y) (hf : ∀ v, e.q (f v) = u.val v) (x : T.V) :
    e.q (a x) = u.val x := by
  have h (k : K) : e.q (shifted (T := T) (X := X) i f x k) = u.val x := by
    rw [shifted,e.proj,hf,← mem.mp u.property]
    change u.val ((T.act k * T.act k⁻¹) x) = _
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  have r : Represents dk (e.q ∘ shifted (T := T) (X := X) i f x) (e.q (a x)) :=
    fun L ↦ ha x (L.comp e.q)
  apply r.unique
  intro L
  simp only [Function.comp_apply,h]
  simp

end FineExterior

end BMSZ.Theory

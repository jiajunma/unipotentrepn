import CombUnipotent.Cartans.BInducing
import CombUnipotent.Cartans.Reindex

/-! # The induced character from the type B cross stabilizer -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical

open Cartans Representation

variable {t u c d l s r : ℕ}

namespace Frame
variable {T A S R B G : Type} {e : B ⊕ G ≃ Axes T A S R} (v : Frame e)

abbrev Stab (v : Frame e) := MulAction.stabilizer (IntegralWeyl B G) v.point

private def realLift (x : v.Stab) : RealWeyl T A S R := ((v.fixes_iff x.val).mp x.property).choose

private theorem realLift_eq (x : v.Stab) :
    realIncl (v.realLift x) * v.chart = v.chart * Wreath.block e x.val :=
  ((v.fixes_iff x.val).mp x.property).choose_spec.2

/-- The unique real normalizer element ξ w ξ⁻¹ above a fixing element w. -/
def conjugate : v.Stab →* RealWeyl T A S R where
  toFun := v.realLift
  map_one' := by
    apply realIncl_injective
    apply mul_right_cancel (b := v.chart)
    simpa using v.realLift_eq 1
  map_mul' x y := by
    apply realIncl_injective
    apply mul_right_cancel (b := v.chart)
    rw [realLift_eq,map_mul,mul_assoc,realLift_eq,← mul_assoc,realLift_eq,mul_assoc,
      Subgroup.coe_mul,map_mul]

theorem conjugate_eq (x : v.Stab) :
    realIncl (v.conjugate x) = v.chart * Wreath.block e x.val * v.chart⁻¹ :=
  eq_mul_inv_of_mul_eq (v.realLift_eq x)

variable [Fintype T] [Fintype B] [Fintype G]

/-- The line is defined on the actual stabilizer. Its sign is computed
by (4.6), using the real normalizer element above. -/
def orbitLine {e : B ⊕ G ≃ Axes T A (Fin s) (Fin r)} (v : Frame e) :
    Line (IntegralWeyl B G) where
  K := v.Stab
  incl := v.Stab.subtype
  inj := v.Stab.subtype_injective
  sign := (imaginaryChar T A s r).comp v.conjugate

end Frame

def toStabilizer (t u c d l s r : ℕ) :
    (productLine t u c d l s r).K ≃* (standard t u c d l s r).Stab :=
  (MonoidHom.ofInjective (productLine t u c d l s r).inj).trans
    (MulEquiv.subgroupCongr (cross_stabilizer t u c d l s r).symm)

theorem lifted (x : Parts t u c d l s r) :
    (standard t u c d l s r).conjugate (toStabilizer t u c d l s r x) = includeFactors x := by
  apply realIncl_injective
  rw [Frame.conjugate_eq]
  change 1 * Wreath.block (axes t u c d l s r) ((productLine t u c d l s r).incl x) *
    1⁻¹ = _
  rw [one_mul,inv_one,mul_one,conjugation]

def toOrbit (t u c d l s r : ℕ) :
    (productLine t u c d l s r).Reindex (standard t u c d l s r).orbitLine where
  ambient := MulEquiv.refl _
  small := toStabilizer t u c d l s r
  incl _ := rfl
  sign x := by
    change imaginary ((standard t u c d l s r).conjugate (toStabilizer t u c d l s r x)) = _
    let y : Parts t u c d l s r := x
    exact (congrArg imaginary (lifted y)).trans (imaginary_inducing y)

theorem induced_product (t u c d l s r : ℕ) :
    (standard t u c d l s r).orbitLine.induced.character =
      (productLine t u c d l s r).induced.character := by
  let E := toOrbit t u c d l s r
  symm
  refine CrossAction.transport _ _ _ _ E.small.toEquiv 1 ?_ ?_
  · intro x
    rw [mul_one,one_mul]
    exact (E.incl x).symm
  · intro x
    rw [line_char,line_char]
    exact E.sign x

/-- The cross-orbit term in Theorem 4.5 is the outer product of the
corresponding terms in Propositions 8.1 and 8.2. -/
theorem induced_character (t u c d l s r : ℕ) :
    (standard t u c d l s r).orbitLine.induced.character =
      (outer (badLine t c d).induced (goodLine u l s r).induced).character := by
  rw [induced_product]
  exact Line.prod_char _ _

end BMSZ.Counting.CartanB

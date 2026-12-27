import CombUnipotent.Cartans.EvenRegroup

/-! # The actual cross-action subgroup and type D sources -/

noncomputable section

namespace BMSZ.Counting.CartanD
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Cartans Orbit Symbols Continuation
variable {p q : ℕ} {xs : DualPart} {H : Type} [Group H]

abbrev OrdersD (xs : DualPart) (p q : ℕ) := Orders (AxisB xs .D) (AxisG xs .D) p q

def ordersD (h : DualOrbit xs (root .D)) (hz : Form xs .D (p,q)) : OrdersD xs p q :=
  order (total h hz rfl)

variable (D : H ≃* integralPair xs .D) (e : OrdersD xs p q)

/-- Both signed groups before the simultaneous orientation cut. -/
def enlarged : OrbitTable H where
  ambient := Cross (AxisB xs .D) (AxisG xs .D)
  incl := (restrict xs .D).comp D.toMonoidHom
  inj := restrict_injective.comp D.injective
  C := All e
  index := Fintype.ofFinite (All e)
  stab z := (rep z).Stab
  sign z := (sign _ _ _ _ false).comp (rep z).conjugate
  quadratic z x := sign_sq false ((rep z).conjugate x)

theorem enlarged_term (z : All e) (g : H) : (enlarged D e).term z g =
    ((rep z).orbitLine false).induced.character (restrict xs .D (D g)) := rfl

theorem full_table (h : DualOrbit xs (root .D)) (hz : Form xs .D (p,q)) (i : Branch) :
    (enlarged D e).Sources D h i (p,q) := by
  by_cases hf : Fits xs .D (p,q)
  · have hr : reduced xs .D (p,q) = (p-rankB xs .D,q-rankB xs .D) := by rw [rankB_eq h]; rfl
    have hw : rankB xs .D ≤ p ∧ rankB xs .D ≤ q := by rw [rankB_eq h]; exact hf
    rw [OrbitTable.Sources,ite_eq_left hf,hr]
    let := Fintype.ofFinite (All e)
    let j := (allOrbits e).trans (indices (total h hz rfl) hw)
    refine ⟨fun z ↦ (j z).val,?_⟩
    intro k g
    refine sum_active j (fun z ↦ (enlarged D e).term z g)
      (fun l ↦ sources h i (p-rankB xs .D,q-rankB xs .D) l (D g)) ?_
      (fun l hl ↦ inactive_D h i l hl _) k
    intro z
    rw [enlarged_term,frame_D h i,rep_entry]
    rfl
  · rw [OrbitTable.Sources,ite_eq_right hf]
    exact excluded h hf e

abbrev crossD (xs : DualPart) := Wreath.joint (AxisB xs .D) (AxisG xs .D)

theorem integral_mem (x : integralPair xs .D) : restrict xs .D x ∈ crossD xs :=
  (joint_iff _).mpr ((mem_even.mp x.1.property).trans (mem_even.mp x.2.property).symm)

/-- Orbits of the determinant-one cross group with the stabilizer
and imaginary character pulled back at the chosen orientation. -/
def orbitTable : OrbitTable H := Restriction.restricted (enlarged D e) (crossD xs)
  (fun g ↦ integral_mem (D g))

theorem table_D (h : DualOrbit xs (root .D)) (hz : Form xs .D (p,q)) (i : Branch) :
    (orbitTable D e).Sources D h i (p,q) :=
  Restriction.sources (enlarged D e) (crossD xs) (fun g ↦ integral_mem (D g))
    (full_table D e h hz i)

end BMSZ.Counting.CartanD

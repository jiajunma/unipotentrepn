import CombUnipotent.Theory.JAMSFixed
import CombUnipotent.Theory.JAMSCentralTest
import CombUnipotent.Theory.JAMSCentralTestProofs

/-! # The greatest proper two-sided ideal over a full central character -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.AdjointSpace

variable {L U : Type} [Ring U] [Algebra ℂ U]
  {g : L → U} {starL : L → L} {χ : Subalgebra.center ℂ U →ₐ[ℂ] ℂ}

/-- Multiplication by a central element intertwines the adjoint actions. -/
def centralMultiple (z : Subalgebra.center ℂ U) (P : Model g starL) : Model g starL :=
  { P with
    q := (LinearMap.mul ℂ U z.val).comp P.q
    equiv := by
      intro x v
      change z.val * P.q (P.d x v) = g x * (z.val * P.q v) - (z.val * P.q v) * g x
      rw [P.equiv, central_left_commutator] }

/-- Pull back an ideal before taking fixed vectors. -/
def inverseIdeal (P : Model g starL) (I : TwoSidedIdeal U) : Submodule ℂ P.V :=
  (I.asIdeal.restrictScalars ℂ).comap P.q

theorem invariant_inverse (P : Model g starL) (I : TwoSidedIdeal U) (x : L) :
    ∀ v ∈ inverseIdeal P I, P.d x v ∈ inverseIdeal P I := by
  intro v h
  change P.q v ∈ I at h
  change P.q (P.d x v) ∈ I
  rw [P.equiv]
  exact commutator_in_ideal I _ _ h

/-- Restriction preserves the adjoint identity since the inverse image
is invariant under every generator and hence under its adjoint. -/
def restrictIdeal (P : Model g starL) (I : TwoSidedIdeal U) : Model g starL where
  V := ↥(inverseIdeal P I)
  d x := (P.d x).restrict (invariant_inverse P I x)
  q := P.q.domRestrict (inverseIdeal P I)
  adj x v w := P.adj x v.val w.val
  equiv x v := P.equiv x v.val

/-- The product with a central element in the kernel passes the test
after arbitrary multiplication on the left and right. -/
theorem centralIdeal_over (hgen : Algebra.adjoin ℂ (Set.range g) = ⊤)
    (hr : ∀ u, Realized g starL u) (z : Subalgebra.center ℂ U) (hz : χ z = 0) :
    z.val ∈ centralIdeal g starL χ := by
  rw [mem_centralIdeal]
  intro a b
  obtain ⟨P, v, hv⟩ := hr (a * b)
  refine ⟨centralMultiple z P, ⟨v, ?_⟩, ?_⟩
  · change z.val * P.q v = a * z.val * b
    rw [hv, ← mul_assoc, Subalgebra.mem_center_iff.mp z.property a]
  · intro w hw
    let y : Subalgebra.center ℂ U := ⟨P.q w, central_of_fixed P hgen w hw⟩
    exact ⟨z * y, rfl, by rw [map_mul, hz, zero_mul]⟩

/-- Every proper ideal over the same character passes the test. -/
theorem le_centralIdeal (hgen : Algebra.adjoin ℂ (Set.range g) = ⊤)
    (hr : ∀ u, Realized g starL u) (I : TwoSidedIdeal U) (hi : I ≠ ⊤)
    (ho : ∀ z : Subalgebra.center ℂ U, χ z = 0 → z.val ∈ I) :
    I ≤ centralIdeal g starL χ := by
  intro u hu
  rw [mem_centralIdeal]
  intro a b
  obtain ⟨P, v, hv⟩ := hr (a * u * b)
  have hvI : v ∈ inverseIdeal P I := by
    change P.q v ∈ I
    rw [hv]
    exact I.mul_mem_right _ _ (I.mul_mem_left _ _ hu)
  refine ⟨restrictIdeal P I, ⟨⟨v, hvI⟩, hv⟩, ?_⟩
  intro w hw
  let z : Subalgebra.center ℂ U :=
    ⟨(restrictIdeal P I).q w, central_of_fixed (restrictIdeal P I) hgen w hw⟩
  exact ⟨z, rfl, character_zero_on_ideal χ I hi ho z w.property⟩

end BMSZ.Theory.Paper.JAMS.AdjointSpace

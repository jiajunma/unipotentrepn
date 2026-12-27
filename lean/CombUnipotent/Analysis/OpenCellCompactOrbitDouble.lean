import CombUnipotent.Analysis.OpenCellCompactOrbitModel

/-! # The subgroup acting transitively on the open orbit -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
variable {J K Ω : Type*} [Group J] [Group K] [TopologicalSpace J] [TopologicalSpace K]
  [TopologicalSpace Ω] [MeasurableSpace K]
  {P : Subgroup J} {p : J → Ω} {i : K →* J} {δ : J → ℝ≥0} {dk : Measure K}
variable {G H X : Type*} [Group G] [Group H] [Group X]
  {a : G →* J} {b : H →* J} {m : G →* H} {j : X →* H}

def lift (a : G →* J) (b : H →* J) (j : X →* H) (z : X × G) :=
  a z.2⁻¹ * b (j z.1)

def shift (z t : X × G) := (z.1*t.1,t.2*z.2)

structure Double (P : Subgroup J) (δ : J → ℝ≥0)
    (a : G →* J) (b : H →* J) (m : G →* H) : Prop where
  commute : ∀ g h, Commute (a g) (b h)
  diagonal : ∀ g, a g * b (m g) ∈ P
  unit : ∀ g, δ (a g * b (m g)) = 1

namespace Double
variable (D : Double P δ a b m)
include D

omit [TopologicalSpace J] in
theorem point_eq (z : X × G) : b (point m j z) = (a z.2 * b (m z.2)) * lift a b j z := by
  simp only [point,lift,map_mul,map_inv]
  rw [(D.commute _ _).eq,← mul_assoc,mul_inv_cancel_right]

omit [TopologicalSpace J] in
theorem mul (z t : X × G) : lift a b j (shift z t) = lift a b j z * lift a b j t := by
  simp only [lift,shift,mul_inv_rev,map_mul]
  rw [mul_assoc (a _),← mul_assoc (a t.2⁻¹), (D.commute _ _).eq,mul_assoc,← mul_assoc]

omit [TopologicalSpace J] in
theorem inv (z : X × G) : lift a b j z⁻¹ = (lift a b j z)⁻¹ := by
  simp only [lift,Prod.fst_inv,Prod.snd_inv,mul_inv_rev,inv_inv,map_inv]
  exact (D.commute _ _).inv_right.eq
end Double

section Compact
variable [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup X] [IsTopologicalGroup J]

omit [IsTopologicalGroup X] in
theorem lift_cont (ha : Continuous a) (hb : Continuous b) (hj : Continuous j) :
    Continuous (lift a b j) :=
  (ha.comp continuous_snd.inv).mul ((hb.comp hj).comp continuous_fst)

/-- Compact containment of the stabilizer of the base point in the
transitive group. -/
def SmallStabilizer (P : Subgroup J) (a : G →* J) (b : H →* J) (j : X →* H) : Prop :=
  ∃ C : Set (X × G), IsCompact C ∧ ∀ z, lift a b j z ∈ P → z ∈ C

variable (R : OrbitModel P p i δ dk) (D : Double P δ a b m)
include R D

omit [IsTopologicalGroup X] in
theorem weight_stabilizer (ha : Continuous a) (hb : Continuous b) (hj : Continuous j)
    (h : SmallStabilizer P a b j) (z : X × G) (hz : lift a b j z ∈ P) :
    δ (lift a b j z) = 1 := by
  obtain ⟨C,hC,he⟩ := h
  have hp (x : X × G) (hx : lift a b j x ∈ P) (n : ℕ) :
      lift a b j x ^ n ∈ lift a b j '' C := by
    have hs : lift a b j (x ^ n) = lift a b j x ^ n := by
      induction n with
      | zero => simp [lift]
      | succ n ih =>
        have ht : x^(n+1) = shift (x^n) x := by
          ext
          · simp [shift,pow_succ]
          · simp [shift,pow_succ']
        rw [ht,D.mul,ih,pow_succ]
    exact ⟨_,he _ (hs ▸ P.pow_mem hx n),hs⟩
  refine R.unity hz (hC.image (lift_cont ha hb hj)) (hp z hz) ?_
  rw [← D.inv]
  exact hp _ (by rw [D.inv]; exact P.inv_mem hz)

omit [IsTopologicalGroup J] [IsTopologicalGroup G] [IsTopologicalGroup X]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace X] in
theorem cell_lift (z : X × G) :
    p (b (point m j z)) = p (lift a b j z) := by
  rw [D.point_eq,R.left (D.diagonal _)]

omit [IsTopologicalGroup J] [IsTopologicalGroup G] [IsTopologicalGroup X]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace X] in
theorem weight_lift (z : X × G) :
    δ (b (point m j z)) = δ (lift a b j z) := by
  rw [D.point_eq,R.covariant _ (D.diagonal _),D.unit,one_mul]

end Compact

end Compact
end BMSZ.Analysis.OpenCell

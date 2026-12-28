import CombUnipotent.Theory.WavefrontGermRealization

/-! # Closedness of a subgroup of squares of index at most two -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k)

/-- The image of squaring is seldom a subgroup. If it is one and
has at most two cosets, Baire gives an open subgroup. -/
theorem closed_squares {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [SigmaCompactSpace G] [BaireSpace G]
    (N : Subgroup G) (sq : ∀ y : G, y*y ∈ N)
    (a : Bool → G) (ha : ∀ x : G, ∃ i y, x = a i * (y*y)) :
    IsClosed (N : Set G) := by
  let D (p : Bool × ℕ) := (fun y ↦ a p.1 * (y*y)) '' compactCovering G p.2
  have hc (p) : IsClosed (D p) :=
    ((isCompact_compactCovering G p.2).image
      (continuous_const.mul (continuous_id.mul continuous_id))).isClosed
  have hD : ⋃ p, D p = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i,y,rfl⟩ := ha x
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp
      (show y ∈ ⋃ n, compactCovering G n by rw [iUnion_compactCovering];trivial)
    exact Set.mem_iUnion.mpr ⟨(i,n),y,hn,rfl⟩
  obtain ⟨p,x,hx⟩ := nonempty_interior_of_iUnion_of_closed hc hD
  apply N.isClosed_of_isOpen
  apply N.isOpen_of_mem_nhds (g := 1)
  have he : ∀ᶠ z in 𝓝 (1 : G), x*z ∈ D p := by
    have h : Tendsto (fun z ↦ x*z) (𝓝 1) (𝓝 x) := by
      have h : Continuous (fun z : G ↦ x*z) := continuous_const.mul continuous_id
      simpa only [mul_one] using h.tendsto 1
    exact h.eventually (mem_interior_iff_mem_nhds.mp hx)
  filter_upwards [he] with z hz
  obtain ⟨b,_,hb⟩ := interior_subset hx
  obtain ⟨c,_,hc⟩ := hz
  change a p.1 * (b*b) = x at hb
  change a p.1 * (c*c) = x*z at hc
  rw [← hb,mul_assoc] at hc
  have hz' : b*b*z ∈ N := (mul_left_cancel hc) ▸ sq c
  change z ∈ N
  simpa only [inv_mul_cancel_left] using N.mul_mem (N.inv_mem (sq b)) hz'

end BMSZ.Theory.WavefrontRow.Incidence.Germs

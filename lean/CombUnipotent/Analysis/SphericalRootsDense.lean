import CombUnipotent.Analysis.SphericalRootsCoverage
import CombUnipotent.Analysis.SphericalRootsLevel

/-! # A dense open cell is conull without algebraicity hypotheses -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity MeasureTheory Filter Topology Matrix
open scoped Pointwise

variable {R : Signature} {n z : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {B K M L : Subgroup G} [LocallyCompactSpace B] [CompactSpace K] [CompactSpace M]
  {C : Triangular.Chart B (w o)} {D : ANCoordinates B K} {O : Opposite C K M L}

def score (A : Model C K z) (D : ANCoordinates B K) (x : G) :=
  |A.test x| * D.weight x ^ 2

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [LocallyCompactSpace B] [CompactSpace K] [T2Space G] [IsTopologicalGroup G] in
theorem Model.test_mul (A : Model C K z) (b : B) (l : L) :
    A.test (b * (l : G)⁻¹) = (principal (A.rep l)).det * (principal (A.rep (b⁻¹ : B))).det := by
  rw [Model.test,_root_.mul_inv_rev,inv_inv,← Subgroup.coe_inv,map_mul,← principal_eq,
    Matrix.mul_assoc,(A.positive_block b⁻¹).stable,← Matrix.mul_assoc (A.rep l),
    ← Matrix.mul_assoc,principal_eq,Matrix.det_mul]

omit [CompactSpace K] [CompactSpace M] in
theorem Opposite.score_eq (O : Opposite C K M L) (A : Model C K z) (D : ANCoordinates B K)
    (b : B) (l : L) : score A D (b * (l : G)⁻¹) = density D l := by
  obtain ⟨k,hk⟩ := O.limit l⁻¹
  simp only [Subgroup.coe_inv,inv_inv] at hk
  have hm := A.opposite_det hk
  have he := A.adjoint.reciprocal D (b : G)
  rw [show D.β b = b by simpa using D.read_β b 1] at he
  change |(principal (A.rep (b⁻¹ : B))).det| * D.weight b ^ 2 = 1 at he
  rw [score,A.test_mul,abs_mul,hm,one_mul,Adjoint.left_scale,mul_pow,← mul_assoc,he,
    one_mul,density]

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [LocallyCompactSpace B] [CompactSpace K] in
theorem closed_B (D : ANCoordinates B K) : IsClosed (B : Set G) := by
  have he : (B : Set G) = {x | D.κ x = 1} := by
    ext g
    constructor
    · intro hg
      simpa using D.read_κ (⟨g,hg⟩ : B) 1
    · intro hg
      change D.κ g = 1 at hg
      have h := D.reconstruct g
      rw [hg,Subgroup.coe_one,mul_one] at h
      exact h ▸ (D.β g).property
  rw [he]
  exact isClosed_eq D.cont_κ continuous_const

theorem Expression.boundary (E : Expression D O) (A : Model C K z)
    {x : G} (hx : x ∈ closure (cell B L)) (ht : A.test x ≠ 0) : x ∈ cell B L := by
  have hχ : Continuous D.weight := by
    rw [show D.weight = _ from funext (weight C D)]
    exact ((half R).continuous.comp (C.H_cont.comp D.cont_β)).rexp
  have hs : Continuous (score A D) :=
    (principal_cont.comp (A.cont.comp continuous_id'.inv)).matrix_det.abs.mul (hχ.pow 2)
  obtain ⟨ε,hε,he⟩ := exists_between
    (show 0 < score A D x from mul_pos (abs_pos.mpr ht) (pow_pos (D.weight_pos _) _))
  let V := {l : L | ε ≤ density D l}
  let W := (fun l : L ↦ (l : G)⁻¹) '' V
  have hw : IsCompact W := (E.compact hε).image continuous_subtypeVal.inv
  have hW := (closed_B D).mul_right_of_isCompact hw
  have hmem : x ∈ (B : Set G) * W := by
    have ho : IsOpen {g | ε < score A D g} := isOpen_lt continuous_const hs
    refine closure_minimal ?_ hW (ho.inter_closure ⟨he,hx⟩)
    intro g hg
    obtain ⟨b,l,rfl⟩ := (cell_iff _ _ _).mp hg.2
    have hv : ε < score A D ((b : G) * (l : G)⁻¹) := hg.1
    rw [O.score_eq] at hv
    exact Set.mem_mul.mpr ⟨b,b.property,_,⟨l,hv.le,rfl⟩,rfl⟩
  obtain ⟨b,hb,_,⟨l,_,rfl⟩,rfl⟩ := Set.mem_mul.mp hmem
  exact (cell_iff _ _ _).mpr ⟨⟨b,hb⟩,l,rfl⟩


namespace Coordinates
variable (P : Coordinates R B K M L n z) (dg : Measure G) [dg.IsHaarMeasure]

theorem dense_test (hd : Dense (cell B L)) (x : G) : x ∈ cell B L ↔ P.matrix.test x ≠ 0 :=
  ⟨P.opposite.test_nonzero P.matrix,P.expression.boundary P.matrix (hd x)⟩

include P in
theorem full_of_dense (hd : Dense (cell B L)) : FullMeasure B L dg := by
  have := P.locallyCompact
  have hc : Continuous P.matrix.test :=
    (principal_cont.comp (P.matrix.cont.comp continuous_id'.inv)).matrix_det
  have h : ∀ᵐ x ∂dg, P.matrix.test x ≠ 0 := by
    apply coefficient_null_clopen dg hc P.matrix.exterior P.matrix.evaluation P.matrix.coefficient
    intro U hu he
    obtain ⟨x,hx,hx'⟩ := hd.exists_mem_open hu.isOpen he
    exact ⟨x,hx',(P.dense_test hd _).mp hx⟩
  exact h.mono fun x hx ↦ (P.dense_test hd x).mpr hx

include P in
theorem full_iff_dense : FullMeasure B L dg ↔ Dense (cell B L) := by
  refine ⟨?_,P.full_of_dense dg⟩
  intro hf x
  rw [mem_closure_iff]
  intro U hu hx
  by_contra h
  apply (hu.measure_pos dg ⟨x,hx⟩).ne'
  refine measure_mono_null ?_ (ae_iff.mp hf)
  intro y hy hz
  exact h ⟨y,hy,hz⟩

end Coordinates
end BMSZ.Analysis.Positive.ClassicalRoots

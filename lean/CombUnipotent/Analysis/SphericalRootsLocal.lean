import CombUnipotent.Analysis.SphericalRootsInterior

/-! # Removing the density or generation input by a local chart and components -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Polar Polar.Tangent Topology Filter MeasureTheory
open scoped Pointwise

variable {R : Signature} {m n z : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B K M L : Subgroup G}

theorem open_product {S : Set G} (h : 1 ∈ interior S)
    (he : ∀ x ∈ S, ∃ a b : G, a * b = x ∧ ∀ y ∈ S, a*y*b ∈ S) :
    IsOpen S := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨a,b,rfl,hm⟩ := he x hx
  have hf : Continuous (fun z : G ↦ a⁻¹*z*b⁻¹) := by fun_prop
  have hu : S ∈ 𝓝 (a⁻¹*(a*b)*b⁻¹) := by
    simpa using mem_interior_iff_mem_nhds.mp h
  refine mem_of_superset ((hf.tendsto (a*b)) hu) ?_
  intro y hy
  simpa only [mul_assoc,mul_inv_cancel_left,inv_mul_cancel,mul_one] using hm _ hy

theorem open_cell (h : cell B L ∈ 𝓝 (1 : G)) : IsOpen (cell B L) := by
  refine open_product (mem_interior_iff_mem_nhds.mpr h) (fun x hx ↦ ?_)
  obtain ⟨b,l,rfl⟩ := (cell_iff _ _ _).mp hx
  exact ⟨b,(l:G)⁻¹,rfl,fun _ hy ↦ cell_translate hy b l⁻¹⟩

theorem open_BK (h : (B:Set G) * (K:Set G) ∈ 𝓝 (1 : G)) :
    IsOpen ((B:Set G) * (K:Set G)) := by
  refine open_product (mem_interior_iff_mem_nhds.mpr h) (fun x hx ↦ ?_)
  obtain ⟨b,k,rfl⟩ := (Raw.split_iff _ _ _).mp hx
  refine ⟨b,k,rfl,fun y hy ↦ ?_⟩
  obtain ⟨c,l,rfl⟩ := (Raw.split_iff _ _ _).mp hy
  exact (Raw.split_iff _ _ _).mpr ⟨b*c,l*k,by simp only [Subgroup.coe_mul,mul_assoc]⟩

variable [T2Space G] [SecondCountableTopology G] [CompactSpace K] [CompactSpace M]
  {C : Triangular.Chart B (w o)} {O : Opposite C K M L}

namespace RawWord
variable (Q : RawWord O) (hi : cell B L ∈ 𝓝 (1 : G)) (hm : Meets M)

omit [SecondCountableTopology G] [CompactSpace M] in
include Q hi hm in
theorem full_product : (B : Set G) * (K : Set G) = Set.univ := by
  have ho := open_BK (mem_of_superset hi Q.subset)
  have hc := C.closed.mul_right_of_isCompact
    (show IsCompact (K : Set G) from isCompact_iff_compactSpace.mpr inferInstance)
  by_contra h
  obtain ⟨m,hm'⟩ := hm _ (show IsClopen ((B : Set G) * (K : Set G))ᶜ from
    (show IsClopen _ from ⟨hc,ho⟩).compl) (Set.nonempty_compl.mpr h)
  exact hm' (Set.mem_mul.mpr ⟨1,B.one_mem,m,O.compact m.property,one_mul _⟩)

def global : ANCoordinates B K :=
  C.iwasawa (by rw [Q.full_product hi hm]; exact dense_univ)

include Q hi hm in
theorem dense_of_interior (A : Model C K z)
    (hs : ∀ k : K, Preserves (A.rep k) → (k:G) ∈ M) :
    Dense (cell B L) := by
  let := borel G
  have : BorelSpace G := ⟨rfl⟩
  have := C.local_B
  let D := Q.global hi hm
  let E := Q.expression D
  let P : Coordinates R B K M L n z :=
    ⟨o,C,D,A,O,E,⟨E.embedding A,open_cell hi⟩⟩
  have := P.locallyCompact
  exact (P.full_iff_dense Measure.haar).mp (P.full_of_meets Measure.haar hs hm)

end RawWord

namespace Adapted
variable {H D : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [NormedRing D] [NormedAlgebra ℝ D] [FiniteDimensional ℝ D]
  {F : Subgroup H} {A : Axis G R} {T : Frame R m F D}
  {V : Realization A T}
  (P : Adapted V K) (U : RootPath V o) (h : Monotone (w o (height R)))
  (u : K) (hu : ∀ s : ℝ, A.a (s • height R) * (u : G) = (u : G) * A.a (-(s • height R)))
  (hk : ∀ g : G, V.proj g ∈ F → g ∈ K)
  (Q : RawWord (P.opposite U h u hu).data)

include hk Q in
theorem big_iff : Dense (bigCell (U.chart h) u) ↔ Meets (compactPart (U.chart h) K) := by
  constructor
  · intro hd
    exact (P.opposite U h u hu).data.meets_of_dense
      ((U.observable.germ.reverse h u hu).dense (P.normal U h) Q hd)
  · intro hm
    have hd := Q.dense_of_interior (P.interior U h u hu hk) hm (P.matrix U h)
      (P.stabilizer U h)
    rw [RootPath.chart,(U.observable.germ.reverse h u hu).image (P.normal U h) Q]
    intro x
    change x ∈ closure ((fun z ↦ z * (u : G)) '' cell A.B (P.opposite U h u hu).L)
    have hf : Continuous (fun z : G ↦ z * (u : G)) := by fun_prop
    simpa only [inv_mul_cancel_right] using image_closure_subset_closure_image hf
      (Set.mem_image_of_mem _ (hd (x*(u : G)⁻¹)))

def fromFrame (hk : ∀ g : G, V.proj g ∈ F → g ∈ K)
    (Q : RawWord (P.opposite U h u hu).data) (hm : Meets (compactPart (U.chart h) K)) :
    Presentation R A.B K n (m+R.rank) :=
  P.presentationOfDense U h u hu Q ((P.big_iff U h u hu hk Q).mpr hm)

def connected [ConnectedSpace G] (hk : ∀ g : G, V.proj g ∈ F → g ∈ K)
    (Q : RawWord (P.opposite U h u hu).data) : Presentation R A.B K n (m+R.rank) :=
  P.fromFrame U h u hu hk Q (fun _ hc he ↦ ⟨1,by rw [hc.eq_univ he]; exact Set.mem_univ _⟩)

end Adapted
end BMSZ.Analysis.Positive.ClassicalRoots

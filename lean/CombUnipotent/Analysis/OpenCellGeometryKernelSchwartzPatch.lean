import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzWindow

/-! # Lifting a compact scalar patch before averaging -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory Filter Topology Metric
open scoped Classical

namespace Packing
open ContDiff

variable {H S I Y₀ V : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group S] [TopologicalSpace S]
  [TopologicalSpace Y₀] [T2Space Y₀] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {pr : H → Y₀} {η : S →* H} {θ : S → ℂ} {P : Bundle pr I V}

/-- The base projection is the left coset map and the cocycle accounts
for the normalized character. No local trivialization of S is required. -/
structure Cosets (P : Bundle pr I V) (η : S →* H) (θ : S → ℂ) : Prop where
  quotient : ∀ x y, pr x = pr y ↔ ∃ s, x = η s * y
  normalized : ∀ s y, θ s * P.C (η s⁻¹ * y) y = 1
  lift : ∀ i, Continuous (P.lift i)

def coord (P : Bundle pr I V) (i : I) (y : H) : H :=
  y * (P.lift i (P.z i (pr y)))⁻¹

def patch (P : Bundle pr I V) (i : I) (t : H → ℝ) (b : ℝ → ℂ) (f : V → ℂ) (y : H) : ℂ :=
  b (t (coord P i y)) * P.extend i (P.factor i) f y

namespace Cosets
variable (Q : Cosets P η θ)

include Q in
omit [IsTopologicalGroup H] [TopologicalSpace S] [T2Space Y₀] in
theorem left (s : S) (y : H) : pr (η s * y) = pr y :=
  (Q.quotient _ _).mpr ⟨s,rfl⟩

include Q in
omit [IsTopologicalGroup H] [TopologicalSpace S] [T2Space Y₀] in
theorem exists_coord (i : I) {y : H} (hy : pr y ∈ P.U i) :
    ∃ s, y = η s * P.lift i (P.z i (pr y)) :=
  (Q.quotient _ _).mp (P.target i _ hy).symm

include Q in
omit [IsTopologicalGroup H] [TopologicalSpace S] [T2Space Y₀] in
theorem coord_left (i : I) (s : S) (y : H) :
    coord P i (η s * y) = η s * coord P i y := by
  rw [coord,coord,Q.left,mul_assoc]

include Q in
omit [T2Space Y₀] in
theorem support_patch [T2Space H] (he : IsProperMap η) {t : H → ℝ} (ht : IsProperMap t)
    {b : ℝ → ℂ} (hb : HasCompactSupport b) (i : I) {f : V → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (patch P i t b f) := by
  let K := (t ∘ η) ⁻¹' tsupport b
  have hk : IsCompact K := (ht.comp he).isCompact_preimage hb
  let m (z : S × V) := η z.1 * P.lift i z.2
  have hm : Continuous m := (he.continuous.comp continuous_fst).mul
    ((Q.lift i).comp continuous_snd)
  apply HasCompactSupport.of_support_subset_isCompact ((hk.prod hf).image hm)
  intro y hy
  have hx : pr y ∈ P.U i := by
    by_contra hn
    exact hy (by simp [patch,Bundle.extend,hn])
  obtain ⟨s,hs⟩ := Q.exists_coord i hx
  have h : coord P i y = η s := by
    unfold coord
    exact mul_inv_eq_of_eq_mul hs
  refine ⟨(s,P.z i (pr y)),⟨?_,?_⟩,hs.symm⟩
  · apply subset_tsupport b
    intro hz
    dsimp only [Function.comp_apply] at hz
    exact hy (by simp [patch,h,hz])
  · apply subset_tsupport f
    intro hz
    dsimp only [Function.comp_apply] at hz
    exact hy (by simp [patch,Bundle.extend,hx,hz])

end Cosets
end Packing
end BMSZ.Analysis.OpenCell.Induction

import CombUnipotent.Analysis.OpenCellCompactRadicalCoverCommute

/-! # Canonical lifting of the radical without a splitting assumption -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace RadicalCover
variable {H A : Type*} [Group H] [Monoid A] {B : H →* A} {N : Subgroup H}
variable (C : Data B N)


include C in
theorem fourth (x : H) (hx : x ∈ N) :
    ∃ y ∈ N, x*x = y*y*(y*y) := by
  obtain ⟨y,hy,e⟩ := C.root x hx
  exact ⟨y,hy,square_eq C.small e.symm⟩

/-- The radical in the cover is the set of squares in the full preimage. -/
def lift (C : Data B N) : Subgroup H where
  carrier := {x | ∃ y ∈ N, x = y*y}
  one_mem' := ⟨1,N.one_mem,(one_mul _).symm⟩
  inv_mem' := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x⁻¹,N.inv_mem hx,mul_inv_rev _ _⟩
  mul_mem' := by
    rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    obtain ⟨x,hx,he⟩ := fourth C u hu
    obtain ⟨y,hy,hf⟩ := fourth C v hv
    obtain ⟨z,hz,h,hm⟩ := corrected C hx hy
    exact ⟨_,N.mul_mem (N.mul_mem (N.mul_mem hx hx) (N.mul_mem hy hy)) hz,
      by rw [he,hf]; exact mul_four _ _ _ (h x hx) (h y hy) hm⟩

theorem lower : lift C ≤ N := by
  rintro _ ⟨x,hx,rfl⟩
  exact N.mul_mem hx hx

theorem surject {x} (h : x ∈ N) : ∃ y ∈ lift C, B y = B x := by
  obtain ⟨y,hy,e⟩ := C.root x h
  exact ⟨_,⟨y,hy,rfl⟩,e⟩

theorem kernel {x} (h : x ∈ lift C) (e : B x = 1) : x = 1 := by
  obtain ⟨y,hy,rfl⟩ := h
  have he := square_eq C.small ((C.unipotent y hy e).trans (map_one B).symm)
  simpa using he

theorem faithful : Set.InjOn B (lift C) := by
  intro x hx y hy he
  apply mul_inv_eq_one.mp
  exact kernel C ((lift C).mul_mem hx ((lift C).inv_mem hy))
    (by rw [map_mul,he,← map_mul,mul_inv_cancel,map_one])

theorem normalize {g : H} (h : ∀ x ∈ N, g*x*g⁻¹ ∈ N) (y) (hy : y ∈ lift C) :
    g*y*g⁻¹ ∈ lift C := by
  obtain ⟨x,hx,rfl⟩ := hy
  exact ⟨_,h x hx,by simp [mul_assoc]⟩

theorem image (x) (hx : x ∈ N) :
    ∃ z y, B z = 1 ∧ y ∈ lift C ∧ x = z*y := by
  obtain ⟨y,hy,he⟩ := surject C hx
  exact ⟨x*y⁻¹,y,by rw [map_mul,← he,← map_mul,mul_inv_cancel,map_one],hy,
    (inv_mul_cancel_right _ _).symm⟩

end RadicalCover

end Compact
end BMSZ.Analysis.OpenCell

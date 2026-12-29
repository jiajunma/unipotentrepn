import CombUnipotent.Howe.WeylMultiply

/-!
# The associated graded algebra of the Weyl representation

Tangent linear forms generate every homogeneous piece by
polarization. Nondegeneracy recovers each such form from a letter.
The degree kernel is the preceding filtration piece.
-/

noncomputable section
namespace BMSZ.Howe
open Module LinearMap
open scoped Classical

variable {E D : Type} [AddCommGroup E] [Module ℂ E] [Ring D] [Algebra ℂ D]
  {B : LinearMap.BilinForm ℂ E}

namespace CCR

variable (a : CCR B D) {n m : ℕ} {u v : D}
variable [Nontrivial D]

theorem mul_linear {f : E → ℂ} (h : f ∈ homogeneous E n) (L : Module.Dual ℂ E) :
    (fun x ↦ L x)*f ∈ homogeneous E (n+1) := by
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨M,rfl⟩ := h
    rw [Nat.add_comm]
    rw [← pow_one (fun x ↦ L x)]
    apply Fischer.extract_product (fun x ↦ L x) (fun x ↦ M x)
    exact fun t ↦ Submodule.subset_span ⟨t • L + M,rfl⟩
  | zero => rw [mul_zero];exact Submodule.zero_mem _
  | add f g _ _ h k => rw [mul_add];exact Submodule.add_mem _ h k
  | smul c f _ h => rw [mul_smul_comm];exact Submodule.smul_mem _ c h

theorem polynomial (hu : u ∈ a.piece n) : a.symbol n u ∈ homogeneous E n := by
  induction n generalizing u with
  | zero =>
    obtain ⟨c,rfl⟩ := a.constant hu
    rw [map_smul,a.symbol_one]
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨0,by ext; simp⟩
  | succ n ih =>
    apply a.step hu
    · intro x hx
      rw [a.zero_symbol hx]
      exact Submodule.zero_mem _
    · intro y x hx
      rw [a.symbol_step y hx]
      exact mul_linear (ih hx) (B.flip y)
    intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy

variable [FiniteDimensional ℂ E] (hB : B.Nondegenerate)
include hB

theorem symbol_image (n : ℕ) :
    (a.piece n).map (a.symbol n) = homogeneous E n := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun u hu ↦ a.polynomial hu)
    (Submodule.span_le.mpr ?_)
  rintro _ ⟨L,rfl⟩
  let y := (B.flip.toDual hB.flip).symm L
  obtain ⟨hy,eq⟩ := a.symbol_word y n
  refine ⟨_,hy,eq.trans ?_⟩
  ext x
  rw [Pi.pow_apply]
  exact congrArg (· ^ n) (LinearMap.BilinForm.apply_toDual_symm_apply
    (B := B.flip) (hB := hB.flip) L x)

theorem symbol_kernel (n : ℕ) :
    a.piece (n+1) ⊓ LinearMap.ker (a.symbol (n+1)) = a.piece n := by
  ext u
  exact ⟨fun h ↦ (a.symbol_iff hB h.1).mp h.2,fun h ↦
    ⟨a.increasing (Nat.le_succ _) h,a.zero_symbol h⟩⟩

end CCR
end BMSZ.Howe

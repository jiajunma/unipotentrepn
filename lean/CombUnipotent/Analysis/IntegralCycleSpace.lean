import CombUnipotent.Analysis.IntegralCycleFibre

/-! # Simultaneous sign readings on stabilizer fibres -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap
open scoped Classical

universe u
variable {I : Type*} {L M N : Type u}
  [AddCommGroup L] [Module ℂ L] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {v : I → L → L} {w : I → M → M} {t : I → N → N}
  {A : Finset I} {ε : I → Bool} {i : I} {x : M}

def bit (b : Bool) : ℂ := if b then -1 else 1

theorem bit_neg (b : Bool) : bit (!b) = -bit b := by cases b <;> simp [bit]

theorem bit_square (b : Bool) : bit b * bit b = 1 := by cases b <;> simp [bit]

/-- Taking the span defines the reading on arbitrary operators as required by ClassOf.
For linear operators it is the simultaneous eigenspace itself. -/
def space (w : I → M → M) (A : Finset I) (ε : I → Bool) :=
  Submodule.span ℂ {x | ∀ i ∈ A, w i x = bit (ε i) • x}

theorem space_transport (f : M ≃ₗ[ℂ] N) (h : ∀ i x, f (w i x) = t i (f x))
    (A : Finset I) (ε : I → Bool) :
    finrank ℂ (space w A ε) = finrank ℂ (space t A ε) := by
  have he : (space w A ε).map f.toLinearMap = space t A ε := by
    rw [space,space,Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩ i hi
      change t i (f z) = bit (ε i) • f z
      rw [← h,hz i hi,map_smul]
    intro hy
    refine ⟨f.symm y,?_,f.apply_symm_apply y⟩
    intro i hi
    apply f.injective
    rw [h,map_smul,f.apply_symm_apply,hy i hi]
  rw [← he,f.finrank_map_eq]

structure System (w : I → M → M) : Prop where
  add : ∀ i x y, w i (x + y) = w i x + w i y
  scalar : ∀ i (c : ℂ) x, w i (c • x) = c • w i x
  square : ∀ i x, w i (w i x) = x
  commute : ∀ i j x, w i (w j x) = w j (w i x)

namespace System
variable (h : System w)
include h

theorem zero (i : I) : w i 0 = 0 := by simpa using h.scalar i 0 (0 : M)

theorem mem : x ∈ space w A ε ↔ ∀ i ∈ A, w i x = bit (ε i) • x := by
  refine ⟨fun hx ↦ ?_,fun he ↦ Submodule.subset_span he⟩
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => intro i _; rw [h.zero,smul_zero]
  | add x y _ _ hx hy => intro i hi; rw [h.add,hx i hi,hy i hi,smul_add]
  | smul c x _ hx => intro i hi; rw [h.scalar,hx i hi,smul_comm]

theorem stable (hx : x ∈ space w A ε) (i : I) : w i x ∈ space w A ε := by
  apply h.mem.mpr
  intro j hj
  rw [h.commute j i,h.mem.mp hx j hj,h.scalar]

theorem project {c : ℂ} (hc : c*c = 1) (i : I) (x : M) :
    w i (x + c • w i x) = c • (x + c • w i x) := by
  rw [h.add,h.scalar,h.square,smul_add,smul_smul,hc,one_smul,add_comm]

theorem extend (hx : x ∈ space w A ε) (i : I) :
    (2⁻¹:ℂ) • (x + bit (ε i) • w i x) ∈ space w (insert i A) ε := by
  have hu := (space w A ε).add_mem hx ((space w A ε).smul_mem (bit (ε i)) (h.stable hx i))
  apply Submodule.smul_mem
  apply h.mem.mpr
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl|hj
  · exact h.project (bit_square _) _ _
  exact h.mem.mp hu _ hj

end System

end BMSZ.Analysis.SectionTen.Moment.Cycle

import CombUnipotent.Cayley.Tensor
import CombUnipotent.Cayley.Canonical

/-! # Orthogonal, stable and nondegenerate summands of (9.6) -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace St
open StringSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {n : ℕ} {l : ℕ} {t : Normal C}
open Analysis

def summand (t : Normal C) (n : ℕ) : Submodule ℂ V :=
  Submodule.span ℂ {x | ∃ (f : Mult t n) (u : Std n), f.val u = x}

theorem mem_summand (f : Mult t n) (u : Std n) : f.val u ∈ summand t n :=
  Submodule.subset_span ⟨f,u,rfl⟩

theorem summand_induction {P : V → Prop} {x : V} (hx : x ∈ summand t n)
    (h : ∀ (f : Mult t n) (u : Std n), P (f.val u)) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x+y)) (hc : ∀ c : ℂ, ∀ x, P x → P (c • x)) : P x := by
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨f,u,rfl⟩ := hy; exact h f u
  | zero => exact hz
  | add y z _ _ ih jh => exact ha y z ih jh
  | smul c y _ ih => exact hc c y ih

variable [FiniteDimensional ℂ V] {s : Kind} (hs : RowType C s 0)
include hs

theorem stable_J {x : V} (hx : x ∈ summand t n) : C.J x ∈ summand t n := by
  apply summand_induction hx
  · intro f u
    rw [(row_spec t hs n).real]
    exact mem_summand _ _
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y h k
    rw [map_add]
    exact Submodule.add_mem _ h k
  · intro c x h
    rw [map_smulₛₗ]
    exact Submodule.smul_mem _ _ h

theorem stable_L {x : V} (hx : x ∈ summand t n) : C.L x ∈ summand t n := by
  apply summand_induction hx
  · intro f u
    rw [(row_spec t hs n).cartan]
    exact mem_summand _ _
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y h k
    rw [map_add]
    exact Submodule.add_mem _ h k
  · intro c x h
    rw [map_smul]
    exact Submodule.smul_mem _ _ h

theorem nondegenerate (t : Normal C) (n : ℕ) :
    (C.B.restrict (summand t n)).Nondegenerate := by
  have left (x : summand t n) (h : ∀ y : summand t n, C.B x.val y.val = 0) : x = 0 := by
    apply Subtype.ext
    by_contra hx
    have hn := C.pos x.val hx
    rw [C.L_move,h ⟨_,stable_L hs (stable_J hs x.prop)⟩,mul_zero,zero_re] at hn
    exact lt_irrefl _ hn
  refine ⟨left,fun x hx ↦ left x fun y ↦ ?_⟩
  rw [C.B_swap,show C.B y.val x.val = 0 from hx y,mul_zero]

theorem orthogonal {m : ℕ} (h : n ≠ m) (f : Mult t n) (g : Mult t m)
    (u : Std n) (v : Std m) : C.B (f.val u) (g.val v) = 0 := by
  obtain ⟨k,hk⟩ := t.raising
  obtain ⟨P⟩ := model_exists hs (pow_eq_zero_of_le (show k ≤ k+n+m+1 by omega) hk)
  exact P.orthogonal (i := ⟨n,by omega⟩) (j := ⟨m,by omega⟩)
    (fun he ↦ h (congrArg Fin.val he)) f g u v

theorem row_dimension (t : Normal C) (n : ℕ) :
    finrank ℂ (Mult t n) + column t.E (n+1) = column t.E n := by
  rw [← (row t hs n).gradingSignature_sum,signature t hs]
  exact t.e.pair_size n

end St

end BMSZ.Cayley

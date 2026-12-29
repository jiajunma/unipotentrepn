import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.Span.Basic

/-! # Stability and vanishing on right multiples of a generating set -/

namespace BMSZ.AC.IdealTransfer
open Module
open scoped Classical

theorem right_left {W : Type} [Ring W] (s : Set W) (u : W) (hc : ∀ a ∈ s, Commute u a)
    {x : W} (hx : x ∈ Submodule.span Wᵐᵒᵖ s) :
  u * x ∈ Submodule.span Wᵐᵒᵖ s :=
  by
    induction hx using Submodule.span_induction with
    | mem a ha =>
        rw [(hc a ha).eq]
        exact (Submodule.span Wᵐᵒᵖ s).smul_mem (MulOpposite.op u) (Submodule.subset_span ha)
    | zero =>
        simpa using (Submodule.span Wᵐᵒᵖ s).zero_mem
    | add x y hx hy ihx ihy =>
        rw [mul_add]
        exact (Submodule.span Wᵐᵒᵖ s).add_mem ihx ihy
    | smul b a ha ih =>
        change u * (a * b.unop) ∈ _
        rw [← mul_assoc]
        exact (Submodule.span Wᵐᵒᵖ s).smul_mem b ih

theorem right_image {W D : Type} [Ring W] [Ring D] (f : W →+* D) (s : Set W) (t : Set D)
    (hf : Set.MapsTo f s t) {x : W} (hx : x ∈ Submodule.span Wᵐᵒᵖ s) :
  f x ∈ Submodule.span Dᵐᵒᵖ t :=
  by
    induction hx using Submodule.span_induction with
    | mem a ha =>
        exact Submodule.subset_span (hf ha)
    | zero =>
        simpa using (Submodule.span Dᵐᵒᵖ t).zero_mem
    | add a b hax hay iha ihb =>
        rw [map_add]
        exact (Submodule.span Dᵐᵒᵖ t).add_mem iha ihb
    | smul b a ha ih =>
        change f (a * b.unop) ∈ _
        rw [map_mul]
        exact (Submodule.span Dᵐᵒᵖ t).smul_mem (MulOpposite.op (f b.unop)) ih

theorem right_zero {k W P T : Type} [Field k] [Ring W] [Algebra k W] [AddCommGroup P] [Module k P]
    [AddCommGroup T] [Module k T] (a : W →ₐ[k] Module.End k P) (q : P →ₗ[k] T)
    (s : Set W) (hs : ∀ u ∈ s, ∀ p, q (a u p) = 0) {x : W}
    (hx : x ∈ Submodule.span Wᵐᵒᵖ s) :
  ∀ p, q (a x p) = 0 :=
  by
    induction hx using Submodule.span_induction with
    | mem y hy =>
        intro p
        exact hs y hy p
    | zero =>
        intro p
        simp
    | add y z _ _ ihy ihz =>
        intro p
        rw [map_add, LinearMap.add_apply, map_add, ihy p, ihz p, add_zero]
    | smul b x _ ih =>
        intro p
        change q (a (x * b.unop) p) = 0
        rw [map_mul]
        exact ih (a b.unop p)

end BMSZ.AC.IdealTransfer

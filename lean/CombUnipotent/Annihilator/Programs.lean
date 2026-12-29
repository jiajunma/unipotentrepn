import CombUnipotent.Annihilator.Characters

/-!
# A test on one dominant Verma module

A word uses tensor products and projections to generalized characters.
Linear combinations are taken after applying the whole word. Both actions
use the same word and the same finite character.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module
open scoped Classical

namespace Programs
variable {E V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (a : E → Module.End ℂ V) (b : E → Module.End ℂ W)

/-- Operate from right to left. The empty word is allowed. -/
def eval (l : List E) (v : V) : V := l.foldr (fun i x ↦ a i x) v

def graph (v : V) (w : W) : Submodule ℂ (V × W) :=
  Submodule.span ℂ (Set.range fun l ↦ (eval a l v,eval b l w))

/-- Equality of linear combinations on the reference vector implies
equality on the second input. -/
def FaithfulAt (v : V) (w : W) : Prop :=
  ∀ z : W, (0,z) ∈ graph a b v w → z = 0

theorem start (v : V) (w : W) : (v,w) ∈ graph a b v w :=
  Submodule.subset_span (Set.mem_range.mpr ⟨[],rfl⟩)

theorem step {v : V} {w : W} {x : V} {y : W} (i : E)
    (h : (x,y) ∈ graph a b v w) : (a i x,b i y) ∈ graph a b v w := by
  let f := (a i).prodMap (b i)
  suffices graph a b v w ≤ (graph a b v w).comap f from this h
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  exact Submodule.subset_span ⟨i :: l,rfl⟩

theorem FaithfulAt.unique {a : E → Module.End ℂ V} {b : E → Module.End ℂ W}
    {v x : V} {w y z : W} (h : FaithfulAt a b v w)
    (hy : (x,y) ∈ graph a b v w) (hz : (x,z) ∈ graph a b v w) : y = z := by
  apply sub_eq_zero.mp
  apply h
  have hs := (graph a b v w).sub_mem hy hz
  simpa only [Prod.mk_sub_mk,sub_self] using hs

end Programs

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {T : Tensors Q}
  {I J : Type} {Y : HighestLabels B I} {A : SmoothGroup} {F : RealFormData A D}
  {S : RealSetting F} {X : RealLabels S J}

def Products.ops {M : I → Fibre D.U} (P : Products T M) (c : Central R) :
    T.F ⊕ B.Weight → Module.End ℂ (KGroup I)
  | .inl f => P.tensor f
  | .inr ν => project M (c.χ ν)

/-- The consequence of Bernstein–Gelfand used for existence in Counting
4.1. Test a formal linear combination of projective functors at a single
dominant Verma, on the full central block. The input on the real side
may be virtual. The group homomorphism and lattice are fixed by the
real tensor presentation. -/
def VermaTest (Z : Standards R Y) (P : Products T Y.obj) (U : RealProducts T X)
    (c : Central R) : Prop :=
  ∀ (ν : B.Weight), R.DominantWeight ν →
    ∀ x ∈ Products.block (fun i ↦ (X.obj i).M) (c.χ ν),
      Programs.FaithfulAt (P.ops c) (U.product.ops c) (Z.verma ν) x

/-- The Weyl translate can be chosen without changing the central block. -/
def HasDominant (R : B.Roots) : Prop :=
  ∀ ν : B.Weight, ∃ w : R.weyl, R.DominantWeight (w.val ν)

end BMSZ.Counting.Continuation.AV

namespace BMSZ.LocalAssumptions
open Counting.Continuation.AV

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {T : Tensors Q}
  {I J : Type} {Y : HighestLabels B I} {A : SmoothGroup} {F : RealFormData A D}
  {S : RealSetting F} {X : RealLabels S J}

class FunctorTest (Z : Standards R Y) (P : Products T Y.obj) (U : RealProducts T X)
    (c : Central R) : Prop where
  faithful : VermaTest Z P U c

end BMSZ.LocalAssumptions

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.NormNum

/-! # Independent differences on one side of a pairing
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Jantzen
open Module
open scoped Classical

variable {k V ι : Type} [Field k] [AddCommGroup V] [Module k V] (b : Basis ι k V) (r : ι → ι) (S : Set ι)

theorem pair_independent (hr : ∀ i ∈ S, r i ∉ S) :
  LinearIndependent k (fun i : S ↦ b i.val - b (r i.val)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  have hcoord : ∑ j ∈ s, g j * (b.repr (b j.val - b (r j.val))) i.val = 0 := by
    have h := congrArg (fun v : V => b.repr v i.val) hsum
    simpa using h
  have hri : r i.val ≠ i.val := by
    intro h
    apply hr i.val i.property
    rw [h]
    exact i.property
  have hcoeff : (b.repr (b i.val - b (r i.val))) i.val = 1 := by
    simp [Basis.repr_self, Ne.symm hri]
  have heq : (∑ j ∈ s, g j * (b.repr (b j.val - b (r j.val))) i.val) =
      g i * (b.repr (b i.val - b (r i.val))) i.val :=
    Finset.sum_eq_single_of_mem i hi (by
      intro j hj hji
      have hjval : j.val ≠ i.val := fun h => hji (Subtype.ext h)
      have hrj : r j.val ≠ i.val := by
        intro h
        apply hr j.val j.property
        rw [h]
        exact i.property
      have hcoef : (b.repr (b j.val - b (r j.val))) i.val = 0 := by
        simp [Basis.repr_self, hjval, hrj]
      rw [hcoef,mul_zero])
  have hterm : g i * (b.repr (b i.val - b (r i.val))) i.val = 0 := heq ▸ hcoord
  rw [hcoeff, mul_one] at hterm
  exact hterm

end BMSZ.Counting.Continuation.AV.Jantzen

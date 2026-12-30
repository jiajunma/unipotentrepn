import CombUnipotent.AC.HomReduction
import CombUnipotent.AC.HomWeights
import CombUnipotent.Howe.CentralPieces

/-!
# A central representative of the relative projection

The discarded terms form a bimodule over the smaller block. Its
preimage is therefore stable under the adjoint action. Lift an
invariant class by taking its orthogonal representative in a
finite-dimensional adjoint model.
-/

noncomputable section

namespace BMSZ.AC.TypeA

open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing


open Module Theory.Paper.JAMS.Family

namespace LastBlock

variable {n : ℕ}

open Theory.Paper.JAMS.AdjointSpace Theory.CentralTrace

theorem lift_fixed (M : Submodule ℂ (Family.linear.U n))
    (hM : ∀ x : Family.linear.Lie n, ∀ v ∈ M, ι ℂ x * v - v * ι ℂ x ∈ M)
    (u : Family.linear.U n)
    (hu : ∀ x : Family.linear.Lie n, ι ℂ x * u - u * ι ℂ x ∈ M) :
    ∃ y : Center n, u - y.val ∈ M := by
  obtain ⟨P,v,rfl⟩ := realize_all (generators .linear n) generator_realized u
  let K := M.comap P.q
  obtain ⟨w,hw,he⟩ := orthogonal_lift K v
  have hs (x) (r) (hr : r ∈ K) : P.d x r ∈ K :=
    invariant_comap P M hM x r hr
  have hf (x) : P.d x w = 0 := by
    refine orthogonal_fixed K _ _ (P.adj x) (hs _) w hw ?_
    have ht : P.d x v ∈ K := by
      rw [Submodule.mem_comap,P.equiv]
      exact hu x
    have ht' := K.sub_mem ht (hs x _ he)
    rwa [map_sub,sub_sub_cancel] at ht'
  refine ⟨⟨P.q w,central_of_fixed P (generators .linear n) w hf⟩,?_⟩
  change P.q v - P.q w ∈ M
  rw [← map_sub]
  exact he

theorem central_representative (c : ℂ) (z : Center (n+1)) :
    ∃ y : Center n, z.val - embed n y.val ∈ discarded n c := by
  obtain ⟨u,hu⟩ := representative c z.val
  let M := (discarded n c).comap (embed n).toLinearMap
  have hM (x : Family.linear.Lie n) (v) (hv : v ∈ M) : ι ℂ x * v - v * ι ℂ x ∈ M := by
    change embed n (ι ℂ x * v - v * ι ℂ x) ∈ discarded n c
    rw [map_sub,map_mul,map_mul]
    have h := discard_multiply c (ι ℂ x) (embed n v) hv
    exact Submodule.sub_mem _ h.1 h.2
  have hf (x : Family.linear.Lie n) : ι ℂ x * u - u * ι ℂ x ∈ M := by
    have h := discard_multiply c (ι ℂ x) _ hu
    have e := Submodule.sub_mem _ h.2 h.1
    rw [sub_mul,mul_sub,Subalgebra.mem_center_iff.mp z.prop,sub_sub_sub_cancel_left] at e
    change embed n (ι ℂ x * u - u * ι ℂ x) ∈ discarded n c
    rwa [map_sub,map_mul,map_mul]
  obtain ⟨y,hy⟩ := lift_fixed M hM u hf
  change embed n (u - y.val) ∈ discarded n c at hy
  rw [map_sub] at hy
  exact ⟨y,sub_add_sub_cancel z.val (embed n u) (embed n y.val) ▸
    Submodule.add_mem _ hu hy⟩

end LastBlock

end BMSZ.AC.TypeA

import CombUnipotent.Annihilator.WeightSequence
import CombUnipotent.Annihilator.WeightLifting

/-! # Weight spaces of an exact sequence of four modules -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.WeightSequence
open Wall Module
open scoped Classical

variable {D : LieData} {B : Flag D} {K M N C : Fibre D.U}

/-- Only the two middle modules need weight bases. -/
theorem rank_weight (i : K.V →ₗ[ℂ] M.V) (f : M.V →ₗ[ℂ] N.V) (p : N.V →ₗ[ℂ] C.V)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hl : i.range = f.ker) (hr : f.range = p.ker)
    (ti : ∀ u x, i (K.d u x) = M.d u (i x))
    (tf : ∀ u x, f (M.d u x) = N.d u (f x))
    (tp : ∀ u x, p (N.d u x) = C.d u (p x))
    (hm : B.WeightBasis M) (hn : B.WeightBasis N) (μ : B.Weight)
    (bm : FiniteDimensional ℂ (B.spaceAt M μ))
    (bc : FiniteDimensional ℂ (B.spaceAt C μ)) :
    FiniteDimensional ℂ (B.spaceAt N μ) ∧
      finrank ℂ (B.spaceAt K μ) + finrank ℂ (B.spaceAt N μ) =
        finrank ℂ (B.spaceAt M μ) + finrank ℂ (B.spaceAt C μ) := by
  have ri := on_weight (M := K) (N := M) i ti μ
  have rf := on_weight (M := M) (N := N) f tf μ
  have rp := on_weight (M := N) (N := C) p tp μ
  refine four_term_rank (i.restrict ri) (f.restrict rf) (p.restrict rp)
    (injective_on _ _ hi)
    (surjective_on _ _ hp (lift_weight (M := N) (N := C) p tp μ hn)) ?_ ?_ bm bc
  · apply exact_on i f ri rf hl
    intro x hx
    exact ⟨x,reflect_weight (M := K) (N := M) i ti μ hi x hx,rfl⟩
  · exact exact_on f p rf rp hr (lift_weight (M := M) (N := N) f tf μ hm)

end BMSZ.Counting.Continuation.AV.WeightSequence

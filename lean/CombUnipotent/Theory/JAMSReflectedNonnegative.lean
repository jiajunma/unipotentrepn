import CombUnipotent.Theory.JAMSReflectedHighest

/-! # The quadratic obstruction on a nonzero finite invariant subspace -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ.Theory.Paper.JAMS.Highest

theorem form_subspace_nonnegative {f : Family} {n : ℕ} (hc : classicalSize f n) (hp : f =
    .orthogonal → n ≠ 2) {V : Type} [AddCommGroup V] [Module ℂ V] (d : f.U n →ₐ[ℂ] Module.End ℂ V)
    (z : ℂ) (hz : ∀ v, d (formQuadratic hc) v = z • v) (S : Submodule ℂ V) (hne : S ≠ ⊥)
    [FiniteDimensional ℂ S] (hs : ∀ x : f.Lie n, ∀ v ∈ S, d (ι ℂ x) v ∈ S) :
    0 ≤ z.re := by
  letI : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hne
  let Y : Fin n → Fin n → Module.End ℂ S := fun i j ↦
    (d (ι ℂ (projectedUnit hc i j))).restrict (hs (projectedUnit hc i j))
  have hr : ReflectedRelations f Y := reflected_subspace_relations hc d S hs
  obtain ⟨μ, w, hw⟩ := reflected_highest_vector hr
  have hq : (∑ i, ∑ j, Y i j (Y j i w)) = z • w :=
    form_restricted_scalar hc d z hz S hs w
  have he := two_scalars w hw.1 z _ (hq.symm.trans (reflected_highest_scalar hr hw))
  rw [he]
  exact reflected_highest_nonnegative hp hr hw

end BMSZ.Theory.Paper.JAMS.Family

import CombUnipotent.Cayley.SymPowerCurves
import CombUnipotent.Cayley.Irreducible
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Irreducibility on the actual homogeneous polynomial space -/

noncomputable section

namespace BMSZ.Cayley.St.Binary
open Module LinearMap Module.End Complex MvPolynomial
open scoped Classical ComplexConjugate

variable {n : ℕ}

attribute [local instance 100] LieRing.ofAssociativeRing

theorem dimension (n : ℕ) : finrank ℂ (Forms n) = n+1 := by
  rw [← (identify n).finrank_eq]
  exact (Module.finrank_fintype_fun_eq_card ℂ).trans (Fintype.card_fin _)

def lie (n : ℕ) : Sl →ₗ⁅ℂ⁆ Module.End ℂ (Forms n) :=
  (identify n).lieConj.toLieHom.comp (triple n).hom

theorem lie_apply (m : Sl) (p : Forms n) :
    lie n m p = identify n ((triple n).hom m ((identify n).symm p)) := rfl

theorem lie_polynomial (m : Sl) (p : Forms n) :
    (lie n m p).val = vectorField m.val p.val := by
  rw [lie_apply,infinitesimal,LinearEquiv.apply_symm_apply]

theorem lie_identify (m : Sl) (x : Std n) :
    lie n m (identify n x) = identify n ((triple n).hom m x) := by
  rw [lie_apply,LinearEquiv.symm_apply_apply]

theorem lie_irreducible (W : Submodule ℂ (Forms n))
    (hw : ∀ m p, p ∈ W → lie n m p ∈ W) : W = ⊥ ∨ W = ⊤ := by
  let U := W.comap (identify n).toLinearMap
  have hu (m : Sl) (x : Std n) (hx : x ∈ U) : (triple n).hom m x ∈ U := by
    change identify n ((triple n).hom m x) ∈ W
    rw [← lie_identify]
    exact hw _ _ hx
  rcases St.irreducible U hu with h|h
  · left
    apply W.eq_bot_iff.mpr
    intro p hp
    obtain ⟨x,rfl⟩ := (identify n).surjective p
    rw [U.eq_bot_iff.mp h x hp,map_zero]
  · right
    apply Submodule.eq_top_iff'.mpr
    intro p
    obtain ⟨x,rfl⟩ := (identify n).surjective p
    exact Submodule.eq_top_iff'.mp h x

theorem stable_deriv (W : Submodule ℂ (Std n)) {f : ℂ → Std n} {x : Std n}
    (hf : HasDerivAt f x 0) (hw : ∀ t, f t ∈ W) : x ∈ W :=
  W.isClosed_of_finiteDimensional.mem_of_tendsto hf.tendsto_slope_zero
    (Filter.Eventually.of_forall fun _ ↦ W.smul_mem _ (W.sub_mem (hw _) (hw _)))

theorem sym_implies_lie (W : Submodule ℂ (Forms n))
    (hw : ∀ g p, p ∈ W → sym n g p ∈ W) :
    ∀ m p, p ∈ W → lie n m p ∈ W := by
  intro m p hp
  obtain ⟨x,rfl⟩ := (identify n).surjective p
  obtain ⟨γ,hγ⟩ := sl_curve m
  rw [lie_identify]
  refine stable_deriv (W.comap (identify n).toLinearMap) (sym_deriv γ m hγ x) ?_
  intro t
  simp only [Submodule.mem_comap,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply]
  exact hw _ _ hp

theorem sym_irreducible (W : Submodule ℂ (Forms n))
    (hw : ∀ g p, p ∈ W → sym n g p ∈ W) : W = ⊥ ∨ W = ⊤ :=
  lie_irreducible W (sym_implies_lie W hw)

end BMSZ.Cayley.St.Binary

import CombUnipotent.Annihilator.OrbitCharacters
import CombUnipotent.Annihilator.Regular

/-! # Virtual shifts for an arbitrary action of the character algebra
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Tensors
open Module Wall RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} (T : Tensors Q)

/-- The same orbit coefficients work for every coefficient module.
No central character data or highest weight realization of the target
is needed. -/
theorem virtual_action [Fintype R.weyl] {V : Type} [AddCommGroup V] [Module ℂ V]
    (K : T.Action V) (lam : B.Weight) (w : K.system.Invariant (Q.action lam)) (δ : Q.Q) :
    Nonempty (Virtual (chart w) ((Q.weights lam).orbit δ)) := by
  obtain ⟨n, F, a, h⟩ := T.orbit_characters δ
  refine ⟨⟨n, F, a, fun f ↦ ?_⟩⟩
  have hc := h ((Q.weights lam).orbit δ) (fun β ↦ by
    simp only [Weights.orbit, Finset.mem_image, Finset.mem_univ, true_and]; rfl)
  have he := congrArg ((irrBasis Q.Q).constr ℂ f) hc
  simp only [map_sum, map_smul, weightSum_apply, Basis.constr_basis] at he
  exact he

end BMSZ.Counting.Continuation.AV.Tensors

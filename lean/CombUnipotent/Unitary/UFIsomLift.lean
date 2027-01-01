import CombUnipotent.Unitary.UFIsomPlus
import CombUnipotent.Unitary.UFIsomScalar
import CombUnipotent.Unitary.UFIsomNorm
import CombUnipotent.Unitary.UFIsomSurj
import CombUnipotent.Unitary.UFIsomModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Each translated tuple comes from a single linear isometry equivalence. -/
theorem hilbertColumnAction_equiv (T : K → Matrix I I ℂ) (U : K →* (V ≃ₗᵢ[ℂ] V)) (h : unitaryMatrixAction T) (k : K)  : ∃ L : PiLp 2 (fun _ : I => V) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : I => V), ∀ x, L x = hilbertColumnAction T U k x := by
  let f : PiLp 2 (fun _ : I => V) →ₗ[ℂ] PiLp 2 (fun _ : I => V) :=
    { toFun := hilbertColumnAction T U k
      map_add' := hilbertColumnAction_add T U k
      map_smul' := hilbertColumnAction_smul T U k }
  let e : PiLp 2 (fun _ : I => V) →ₗᵢ[ℂ] PiLp 2 (fun _ : I => V) :=
    { toLinearMap := f
      norm_map' := hilbertColumnAction_norm T U h k }
  refine ⟨LinearIsometryEquiv.ofSurjective e ?_, ?_⟩
  · exact hilbertColumnAction_surjective T U h k
  · intro x
    rfl

end BMSZ.Theory.Paper.JAMS

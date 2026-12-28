import CombUnipotent.Theory.SiegelInfinitesimalRelations

/-! # Stability under complexified derivatives -/

noncomputable section

namespace BMSZ.Theory.SiegelInfinitesimal
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open SiegelPolynomial SiegelHighest
open scoped ContDiff

variable {m n : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {f g : H Q → ℂ}

variable {P : Mat m → ℂ} {X Y Z : Mat m}

open Filter Topology

variable {V : Submodule ℂ (H Q → ℂ)}

def shift (s : Bool) (Y : H Q) :=
  if s then SiegelRegular.right Y else SiegelRegular.left Y

def Invariant (s : Bool) (V : Submodule ℂ (H Q → ℂ)) : Prop :=
  ∀ Y f, f ∈ V → shift s Y f ∈ V

theorem shifts (s : Bool) (h : Real Q X) (f : H Q → ℂ) (A : H Q) (t : ℝ) :
    shift s (h.curve t) f A = f (path s h A t) := by
  cases s <;> rfl

theorem tangent_real (s : Bool) (h : Real Q X) (hf : f ∈ Holomorphic Q) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (shift s (h.curve t) f - shift s (h.curve 0) f))
      (𝓝[≠] 0) (𝓝 (D Q s X f)) := by
  rw [tendsto_pi_nhds]
  intro A
  simpa only [zero_add,Pi.smul_apply,Pi.sub_apply,shifts]
    using hasDerivAt_iff_tendsto_slope_zero.mp (D.derivative s h hf A)

variable {s : Bool}

theorem Invariant.real (h : Invariant s V) [FiniteDimensional ℂ V]
    (hf : f ∈ V) (he : f ∈ Holomorphic Q) (hx : Real Q X) : D Q s X f ∈ V :=
  V.isClosed_of_finiteDimensional.mem_of_tendsto (tangent_real s hx he)
    (Eventually.of_forall fun _t ↦ V.smul_of_tower_mem _ (V.sub_mem (h _ f hf) (h _ f hf)))

def Differential (s : Bool) (V : Submodule ℂ (H Q → ℂ)) : Prop :=
  ∀ X, Q.sharp X = -X → ∀ f ∈ V, D Q s X f ∈ V

theorem Invariant.differential (h : Invariant s V) (hu : Q.Jᴴ = Q.T)
    [FiniteDimensional ℂ V] (he : V ≤ Holomorphic Q) : Differential s V := by
  intro X hx f hf
  obtain ⟨Y,Z,hy,hz,e,hx'⟩ := Q.decompose hu X
  rw [e,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
  exact V.add_mem (h.real hf (he hf) ⟨hy,(hx' hx).1⟩)
    (V.smul_mem _ (h.real hf (he hf) ⟨hz,(hx' hx).2⟩))

theorem Invariant.both (h : SiegelRegular.Both V) (s : Bool) : Invariant s V := by
  cases s
  · exact h.1
  exact h.2

end BMSZ.Theory.SiegelInfinitesimal

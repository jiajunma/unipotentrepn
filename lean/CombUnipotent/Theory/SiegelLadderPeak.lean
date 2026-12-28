import CombUnipotent.Theory.SiegelLadderJoint

/-! # Existence of a highest function -/

noncomputable section

namespace BMSZ.Theory.SiegelLadder
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open SiegelPolynomial SiegelHighest
open scoped ContDiff
open SiegelInfinitesimal
open SiegelPropagation

variable {m n : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {f g : H Q → ℂ}

variable {P : Mat m → ℂ} {X Y Z : Mat m}

variable {s : Bool} {V : Submodule ℂ (H Q → ℂ)}
  {i j : Fin m} {μ : Fin m → ℂ}
variable {k : Fin m}

theorem top (hu : Q.Jᴴ = Q.T) (p : Paired Q) [FiniteDimensional ℂ V]
    (h : V ≠ ⊥) (d : Differential s V) (e : V ≤ Holomorphic Q) :
    ∃ f ∈ V, f ≠ 0 ∧ ∃ μ, Peak s μ f := by
  obtain ⟨c,⟨z,hz,hn,he⟩,hm⟩ := maximum h (level Q s) (fun _ ↦ level_mem d)
  let W := V ⊓ (level Q s).eigenspace c
  have hw : W ≠ ⊥ := W.ne_bot_iff.mpr
    ⟨z,⟨hz,Module.End.mem_eigenspace_iff.mpr he⟩,hn⟩
  have dw : Diagonal s W := by
    intro k y hy
    refine ⟨d _ (root_skew _ _ _ _) y hy.1,Module.End.mem_eigenspace_iff.mpr ?_⟩
    exact level_diag hu p (e hy.1) (Module.End.mem_eigenspace_iff.mp hy.2) k
  obtain ⟨f,hf,hn',μ,hμ⟩ := simultaneous hu p hw dw (inf_le_left.trans e)
  refine ⟨f,hf.1,hn',μ,hμ,fun i j hij ↦ ?_⟩
  by_contra ne
  have hl := level_shift hu p (e hf.1) (Module.End.mem_eigenspace_iff.mp hf.2) i j
  have hk := hm _ ⟨A Q s i j f,d _ (root_skew _ _ _ _) f hf.1,ne,hl⟩
  rw [Complex.add_re] at hk
  exact (not_lt_of_ge hk) (lt_add_of_pos_right _ (gain_positive hij))

end BMSZ.Theory.SiegelLadder

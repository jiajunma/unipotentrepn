import CombUnipotent.Theory.SiegelLadderSpectrum

/-! # Simultaneous eigenvectors for the paired diagonals -/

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

def Diagonal (s : Bool) (V : Submodule ℂ (H Q → ℂ)) :=
  ∀ i, ∀ f ∈ V, A Q s i i f ∈ V

theorem joint (hu : Q.Jᴴ = Q.T) (p : Paired Q) [FiniteDimensional ℂ V]
    (h : V ≠ ⊥) (d : Diagonal s V) (e : V ≤ Holomorphic Q) (t : Finset (Fin m)) :
    ∃ f ∈ V, f ≠ 0 ∧ ∀ k ∈ t, ∃ c : ℂ, A Q s k k f = c • f := by
  induction t using Finset.induction_on generalizing V with
  | empty =>
    obtain ⟨f,hf,hn⟩ := V.ne_bot_iff.mp h
    exact ⟨f,hf,hn,by simp⟩
  | @insert i t _ ih =>
    obtain ⟨c,z,hz,hn,he⟩ := nonempty h _ (d i)
    let W := V ⊓ (A Q s i i).eigenspace c
    have hw : W ≠ ⊥ := W.ne_bot_iff.mpr
      ⟨z,⟨hz,Module.End.mem_eigenspace_iff.mpr he⟩,hn⟩
    have dw : Diagonal s W := by
      intro k y hy
      refine ⟨d k y hy.1,Module.End.mem_eigenspace_iff.mpr ?_⟩
      rw [SiegelLadder.commute hu p (e hy.1),Module.End.mem_eigenspace_iff.mp hy.2,map_smul]
    obtain ⟨f,hf,hn',hs⟩ := ih hw dw (inf_le_left.trans e)
    refine ⟨f,hf.1,hn',fun k hk ↦ ?_⟩
    rcases Finset.mem_insert.mp hk with rfl|ht
    · exact ⟨c,Module.End.mem_eigenspace_iff.mp hf.2⟩
    exact hs k ht

theorem simultaneous (hu : Q.Jᴴ = Q.T) (p : Paired Q) [FiniteDimensional ℂ V]
    (h : V ≠ ⊥) (d : Diagonal s V) (e : V ≤ Holomorphic Q) :
    ∃ f ∈ V, f ≠ 0 ∧ ∃ μ, Weight s μ f := by
  obtain ⟨f,hf,hn,he⟩ := joint hu p h d e Finset.univ
  exact ⟨f,hf,hn,fun i ↦ (he i (Finset.mem_univ i)).choose,
    fun i ↦ (he i (Finset.mem_univ i)).choose_spec⟩

end BMSZ.Theory.SiegelLadder

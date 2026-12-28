import CombUnipotent.Theory.SiegelLadderPeak

/-! # Extraction for both regular actions -/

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

def fixed (Q : Form (Fin m) b) (μ : Fin m → ℂ) : Submodule ℂ (H Q → ℂ) where
  carrier := {f | Peak true μ f}
  zero_mem' := ⟨fun i ↦ by simp,fun i j _ ↦ by simp⟩
  add_mem' {f g} hf hg := by
    change Peak true μ f at hf
    change Peak true μ g at hg
    constructor
    · intro i
      rw [map_add,hf.1,hg.1,smul_add]
    intro i j h
    rw [map_add,hf.2 i j h,hg.2 i j h,zero_add]
  smul_mem' c f hf := by
    change Peak true μ f at hf
    constructor
    · intro i
      rw [map_smul,hf.1,smul_comm]
    intro i j h
    rw [map_smul,hf.2 i j h,smul_zero]

theorem cross (hu : Q.Jᴴ = Q.T) (hf : f ∈ Holomorphic Q)
    (h : Peak true μ f) (hx : Q.sharp X = -X) : Peak true μ (D Q false X f) := by
  constructor
  · intro i
    have he := h.1 i
    unfold A at he ⊢
    rw [D.commute hu hf (root_skew _ _ _ _) hx,he,map_smul]
  intro i j hij
  have he := h.2 i j hij
  unfold A at he ⊢
  rw [D.commute hu hf (root_skew _ _ _ _) hx,he,map_zero]

theorem both (hu : Q.Jᴴ = Q.T) (p : Paired Q) [FiniteDimensional ℂ V]
    (h : V ≠ ⊥) (d : Differential true V) (l : Differential false V)
    (e : V ≤ Holomorphic Q) : ∃ f ∈ V, f ≠ 0 ∧ ∃ μ, Peak true μ f ∧ Upper false f := by
  obtain ⟨f,hf,hn,μ,hμ⟩ := top hu p h d e
  let W := V ⊓ fixed Q μ
  have hw : W ≠ ⊥ := W.ne_bot_iff.mpr ⟨f,⟨hf,hμ⟩,hn⟩
  have dw : Differential false W :=
    fun X hx g hg ↦ ⟨l X hx _ hg.1,cross hu (e hg.1) hg.2 hx⟩
  obtain ⟨g,hg,hn',_,hp⟩ := top hu p hw dw (inf_le_left.trans e)
  exact ⟨g,hg.1,hn',μ,hg.2,hp.2⟩

theorem extract (hu : Q.Jᴴ = Q.T) (p : Paired Q) [FiniteDimensional ℂ V]
    (h : V ≠ ⊥) (d : SiegelRegular.Both V) (e : V ≤ Holomorphic Q) :
    ∃ f ∈ V, f ≠ 0 ∧ ∃ μ, Peak true μ f ∧ Upper false f :=
  both hu p h ((Invariant.both d true).differential hu e)
    ((Invariant.both d false).differential hu e) e

end BMSZ.Theory.SiegelLadder

import CombUnipotent.AC.HomIdentity
import CombUnipotent.Howe.SymbolSeparation

/-!
# The unique central word for the downward substitution in AH5

Use the matrix flag separation theorem. This permits stating (21) for
any supplied evaluation polynomial without an extra surjectivity input.
-/

noncomputable section

namespace BMSZ.AC.TypeA

open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

open Module Howe Howe.JointTest Analysis.SectionTen.Moment Fock
open Theory.Paper.JAMS.Family Theory.CentralTrace
open BMSZ.Counting.Continuation.AV

variable {n N : ℕ}

theorem coordinates_all (μ : Dual ℂ (matrixDiagonal .linear n)) :
    spectralWeight (fun i ↦ μ (linearCoordinate i)) = μ := by
  ext H
  have e : ∑ i : Fin n, H.val.val i i • linearCoordinate i = H := by
    let K := ∑ i : Fin n, H.val.val i i • linearCoordinate i
    have h (j : Fin n) : K.val.val j j = H.val.val j j := by
      change cartanCoordinate .linear j (∑ i : Fin n, H.val.val i i • linearCoordinate i) = _
      rw [map_sum]
      simp only [map_smul,smul_eq_mul]
      change ∑ i : Fin n, H.val.val i i * (linearCoordinate i).val.val j j = _
      simp [linearCoordinate]
    change K = H
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    by_cases hij : i = j
    · subst j; exact h i
    exact ((show K.val.val.IsDiag from K.prop) hij).trans
      ((show H.val.val.IsDiag from H.prop) hij).symm
  rw [spectral_apply]
  conv => rhs; rw [← e,map_sum]
  simp only [map_smul,smul_eq_mul,mul_comm]

theorem charAt_ext (z w : Center n) (h : ∀ l : Fin n → ℂ, charAt l z = charAt l w) :
    z = w := by
  apply (matrixRoots .linear n).canonical_separates
  intro μ
  have e := coordinates_all μ
  exact e ▸ h (fun i ↦ μ (linearCoordinate i))

def downward (N : ℕ) (s : Fin n → ℂ) (i : Fin N) : ℂ :=
  if hi : i.val < n then -s ⟨i.val,hi⟩ else rhoTail N n i.val

theorem downward_head (s : Fin n → ℂ) (i : Fin N) (a : Fin n) (h : i.val = a.val) :
    downward N s i = -s a := by
  have hi : i.val < n := h ▸ a.isLt
  rw [downward,dite_eq_left hi,show (⟨i.val,hi⟩ : Fin n) = a from Fin.ext h]

theorem downward_tail (s : Fin n → ℂ) (i : Fin N) (h : n ≤ i.val) :
    downward N s i = rhoTail N n i.val := by
  rw [downward,dite_eq_right (not_lt.mpr h)]

theorem unique_downward (hn : n ≤ N) (x : Center N) :
    ∃! z : Center n, ∀ s : Fin n → ℂ, charAt s z = charAt (downward N s) x := by
  obtain ⟨z,hz,_⟩ := hom_central_identity hn x
  have e (s : Fin n → ℂ) := hz s _ (downward_head s) (downward_tail s)
  exact ⟨z,e,fun w hw ↦ charAt_ext w z fun s ↦ (hw s).trans (e s).symm⟩

theorem hom_downward {E V : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup V] [Module ℂ V] {H : ClassicalSpace E}
    (b : Darboux H (Fin N × Fin n)) {ρ : E →ₗ[ℂ] End ℂ V} (h : Quantization.CCR H ρ)
    (hn : n ≤ N) (x : Center N) (z : Center n)
    (hz : ∀ s, charAt s z = charAt (downward N s) x) :
    leftAct b h x.val = rightAct b h z.val := by
  obtain ⟨w,hw,he⟩ := hom_central_identity hn x
  have e : z = w := charAt_ext z w fun s ↦
    (hz s).trans (hw s _ (downward_head s) (downward_tail s)).symm
  rw [e]
  exact he b h

end BMSZ.AC.TypeA

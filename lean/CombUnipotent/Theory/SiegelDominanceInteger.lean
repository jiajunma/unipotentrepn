import CombUnipotent.Theory.SiegelDominanceProducts

/-! # Excluding half-integral spin weights on polynomial functions -/

noncomputable section

namespace BMSZ.Theory.SiegelDominance
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open SiegelPolynomial SiegelHighest
open scoped ContDiff
open SiegelInfinitesimal
open SiegelPropagation
open SiegelLadder

variable {m n : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {f g : H Q → ℂ}

variable {P : Mat m → ℂ} {X Y Z : Mat m}

variable {s : Bool} {V : Submodule ℂ (H Q → ℂ)}
  {i j : Fin m} {μ : Fin m → ℂ}
variable {k : Fin m}

theorem integer {c : ℂ} (h : Pieces k f) (he : A Q true k k f = c • f) (hn : f ≠ 0) :
    ∃ z : ℤ, (z:ℂ) = c := by
  by_contra h₀
  push Not at h₀
  let T := A Q true k k
  let W := ⨆ (x : ℂ) (_ : x ≠ c), T.eigenspace x
  have hw {g : H Q → ℂ} (hg : Pieces k g) : g ∈ W := by
    induction hg with
    | single hp =>
      obtain ⟨_,z,hz⟩ := hp
      have hi : T.eigenspace (z:ℂ) ≤ W :=
        le_iSup_of_le (z:ℂ) (le_iSup_of_le (h₀ z) le_rfl)
      exact hi (Module.End.mem_eigenspace_iff.mpr hz)
    | add _ _ hu hv => exact W.add_mem hu hv
  exact hn (Submodule.disjoint_def.mp (Module.End.eigenspaces_iSupIndep T c)
    _ (Module.End.mem_eigenspace_iff.mpr he) (hw h))

theorem natural (hu : Q.Jᴴ = Q.T) (p : Paired Q) (hf : Expression f)
    (hw : Weight true μ f) (hn : f ≠ 0) (hi : 0 ≤ (μ i).re) :
    ∃ r : ℕ, (r:ℂ) = μ i := by
  obtain ⟨z,hz⟩ := integer (SiegelDominance.split hu p hf i) (hw i) hn
  rw [← hz,Complex.intCast_re] at hi
  have h : 0 ≤ z := by exact_mod_cast hi
  exact ⟨z.toNat,by rw [← hz,← Int.cast_natCast,Int.toNat_of_nonneg h]⟩

theorem half (hm : m = SiegelBasis.degree b n) :
    2*n ≤ m ∧ m ≤ 2*n+1 := by
  cases b <;> simp [SiegelBasis.degree] at hm <;> omega

theorem extend (hm : m = SiegelBasis.degree b n) (p : Paired Q)
    (hw : Weight true μ f) (hn : f ≠ 0)
    (x : Fin n → ℕ)
    (hx : ∀ i, (x i:ℂ) = μ (Fin.castLE (show n ≤ m by have := half hm; omega) i)) :
    weight x = μ := by
  have hd := half hm
  have h (i : Fin m) (hi : i.val < n) : weight x i = μ i := by
    let j : Fin n := ⟨i.val,hi⟩
    exact (SiegelHighest.start hd.1 x j).trans (hx j)
  ext1 i
  by_cases hi : i.val < n
  · exact h i hi
  have he : i.rev.val = m - (i.val + 1) := Fin.val_rev _
  by_cases hj : i.rev.val < n
  · have ha := h i.rev hj
    rw [SiegelHighest.flip,reverse p hw hn,neg_inj] at ha
    exact ha
  have hs : i.rev = i := by ext; omega
  rw [middle p hw hn hs,weight,hs,sub_self]

end BMSZ.Theory.SiegelDominance

import CombUnipotent.Theory.SiegelOrthogonalComplement

/-! # Simplicity at a fixed right highest weight -/

noncomputable section

namespace BMSZ.Theory.SiegelOrthogonal
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open SiegelPolynomial SiegelHighest
open scoped ContDiff
open SiegelInfinitesimal
open SiegelPropagation
open SiegelLadder
open SiegelColumns SiegelMinor
open SiegelRegular

variable {m n : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {f g : H Q → ℂ}

variable {P : Mat m → ℂ} {X Y Z : Mat m}

variable {s : Bool} {V : Submodule ℂ (H Q → ℂ)}
  {i j : Fin m} {μ : Fin m → ℂ}
variable {k : Fin m}

theorem extract (hu : Q.Jᴴ = Q.T) (p : Paired Q) [FiniteDimensional ℂ V]
    (e : ∀ f ∈ V, Expression f) (d : Stable V) (hn : V ≠ ⊥) :
    ∃ f ∈ V, f ≠ 0 ∧ Upper false f := by
  have he : V ≤ Holomorphic Q := fun f hf ↦ (e f hf).mem
  have di : Invariant false V := d
  obtain ⟨f,hf,h₀,_,hp⟩ := SiegelLadder.top hu p hn (di.differential hu he) he
  exact ⟨f,hf,h₀,hp.2⟩

theorem simple [CompactSpace (H Q)] (hu : Q.Jᴴ = Q.T) (p : Paired Q) (gen : Generated Q)
    [FiniteDimensional ℂ V] (e : ∀ f ∈ V, Expression f) (d : Stable V)
    (hn : V ≠ ⊥) (fx : V ≤ SiegelLadder.fixed Q μ) : Simple V := by
  refine ⟨inferInstance,d,hn,?_⟩
  intro U hu' hs hh
  by_contra hl
  obtain ⟨W,hw,hd,hz,dis⟩ :=
    SiegelOrthogonal.split (V := V) (fun f hf ↦ (e f hf).finite.cont) (lt_of_le_not_ge hu' hl) d hs
  let _ := Submodule.finiteDimensional_of_le hu'
  let _ := Submodule.finiteDimensional_of_le hw
  obtain ⟨f,hf,h₀,hp⟩ := SiegelOrthogonal.extract hu p (fun _ ht ↦ e _ (hu' ht)) hs hh
  obtain ⟨g,hg,h₁,hq⟩ := SiegelOrthogonal.extract hu p (fun _ ht ↦ e _ (hw ht)) hd hz
  have he := unique_polynomial hu gen (e _ (hu' hf)) (e _ (hw hg))
    (fx (hu' hf)) (fx (hw hg)) hp hq h₁
  exact h₀ (Submodule.disjoint_def.mp dis f hf (by rw [he]; exact W.smul_mem _ hg))

theorem column [CompactSpace (H Q)] (hm : 0 < m) (h : n ≤ m)
    (hu : Q.Jᴴ = Q.T) (p : Paired Q) (gen : Generated Q) (x : Dominant n) :
    Simple (space Q x) := by
  let _ := SiegelTableau.finite hm Q x
  exact simple hu p gen (fun _ hf ↦ SiegelPolynomial.column x hf)
    (SiegelTableau.stable hm Q x) (SiegelTableau.nonzero hm h Q x)
    (SiegelTableau.highest h hu p x)

end BMSZ.Theory.SiegelOrthogonal

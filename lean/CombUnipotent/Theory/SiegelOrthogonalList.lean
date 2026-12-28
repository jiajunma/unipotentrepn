import CombUnipotent.Theory.SiegelOrthogonalCopy

/-! # Classification on the defining compact orthogonal and symplectic groups -/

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

variable [CompactSpace (H Q)]

theorem list (hd : m = SiegelBasis.degree b n) (hm : 0 < m)
    (hu : Q.Jᴴ = Q.T) (p : Paired Q) (gen : Generated Q) :
    Classification Q n := by
  have h : n ≤ m := by have := SiegelDominance.half hd; omega
  refine ⟨SiegelOrthogonal.column hm h hu p gen,?_⟩
  intro W hw hc
  let _ := hw.full.finite
  obtain ⟨x,g,hg,h₀,hp,hl⟩ := SiegelDominance.extracted hd hu p
    hw.full.nonzero hw.full.stable (fun _ ↦ polynomial hw hc)
  have u := SiegelOrthogonal.column hm h hu p gen x
  let _ := u.finite
  obtain ⟨f,hf,hn,hf'⟩ := SiegelOrthogonal.extract hu p
    (fun _ hx ↦ SiegelPolynomial.column x hx) u.stable u.nonzero
  have hq : Peak true (SiegelHighest.weight x.val) f := SiegelTableau.highest h hu p x hf
  have he := unique_polynomial hu gen (polynomial hw hc hg) (SiegelPolynomial.column x hf)
    hp hq hl hf' hn
  exact ⟨x,copies (f := g) u hw (by rw [he]; exact (space Q x).smul_mem _ hf) hg h₀⟩

theorem standard (b : Bool) (n : ℕ) [CompactSpace (H (SiegelBasis.standard b n))]
    (h : 0 < SiegelBasis.degree b n) (gen : Generated (SiegelBasis.standard b n)) :
    SiegelBasis.HighestWeights b n :=
  list rfl h (SiegelInfinitesimal.standard rfl) (SiegelBasis.paired rfl) gen

end BMSZ.Theory.SiegelOrthogonal

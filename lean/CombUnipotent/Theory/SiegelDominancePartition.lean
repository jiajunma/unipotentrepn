import CombUnipotent.Theory.SiegelDominanceInteger

/-! # The paired highest weight is a partition -/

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

open SiegelColumns

theorem dominant (hm : m = SiegelBasis.degree b n) (hu : Q.Jᴴ = Q.T) (p : Paired Q)
    (hf : Expression f) (hp : Peak true μ f) (hn : f ≠ 0) :
    ∃ x : Dominant n, weight x.val = μ := by
  obtain ⟨V,hv,d,h⟩ := polynomial hu hf
  have hd := half hm
  let e : Fin n → Fin m := Fin.castLE (show n ≤ m by omega)
  have he (i : Fin n) : ∃ r : ℕ, (r:ℂ) = μ (e i) := by
    apply natural hu p hf hp.1 hn
    exact nonnegative hm hu p d h hf.mem hp hn i.isLt
  choose x hx using he
  have ht : Antitone x := by
    intro i j hij
    have hr := SiegelDominance.antitone hm hu p d h hf.mem hp hn
      (show e i ≤ e j from hij) j.isLt
    rw [← hx i,← hx j,Complex.natCast_re,Complex.natCast_re] at hr
    exact_mod_cast hr
  exact ⟨⟨x,ht⟩,extend hm p hp.1 hn x hx⟩

theorem extracted (hm : m = SiegelBasis.degree b n) (hu : Q.Jᴴ = Q.T) (p : Paired Q)
    [FiniteDimensional ℂ V] (h : V ≠ ⊥) (d : SiegelRegular.Both V)
    (e : ∀ f ∈ V, Expression f) :
    ∃ x : Dominant n, ∃ f ∈ V, f ≠ 0 ∧ Peak true (weight x.val) f ∧ Upper false f := by
  obtain ⟨f,hf,hn,μ,hμ,hl⟩ := SiegelLadder.extract hu p h d (fun g hg ↦ (e g hg).mem)
  obtain ⟨x,hx⟩ := dominant hm hu p (e f hf) hμ hn
  exact ⟨x,f,hf,hn,hx.symm ▸ hμ,hl⟩

end BMSZ.Theory.SiegelDominance

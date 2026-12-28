import CombUnipotent.Theory.SiegelTableauDerivative

/-! # Every flag minor word is highest on the right -/

noncomputable section

namespace BMSZ.Theory.SiegelTableau
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open SiegelPolynomial SiegelHighest
open scoped ContDiff
open SiegelInfinitesimal
open SiegelPropagation
open SiegelLadder
open SiegelColumns SiegelMinor

variable {m n : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {f g : H Q → ℂ}

variable {P : Mat m → ℂ} {X Y Z : Mat m}

variable {s : Bool} {V : Submodule ℂ (H Q → ℂ)}
  {i j : Fin m} {μ : Fin m → ℂ}
variable {k : Fin m}
variable {x : Fin n → ℕ} {r N : ℕ}

open SiegelPrincipalWord

theorem peak (h : n ≤ m) (hu : Q.Jᴴ = Q.T) (p : Paired Q) (hx : Antitone x)
    (hb : ∀ i, x i ≤ N) (T : Rows m) :
    Peak true (SiegelHighest.weight x) (SiegelColumns.coefficient Q x N T) := by
  constructor
  · intro i
    rw [SiegelTableau.eigen h x N T hu p i i le_rfl,diagonal h hx hb p]
  intro i j hij
  rw [SiegelTableau.eigen h x N T hu p i j hij.le,drop p h x N hij,zero_smul]

theorem highest (h : n ≤ m) (hu : Q.Jᴴ = Q.T) (p : Paired Q) (x : Dominant n) :
    space Q x ≤ SiegelLadder.fixed Q (SiegelHighest.weight x.val) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨T,rfl⟩
  have hb (i) : x.val i ≤ ∑ r, x.val r :=
    Finset.single_le_sum (f := x.val) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  exact SiegelTableau.peak h hu p x.prop hb T

theorem leading (hm : 0 < m) (h : n ≤ m) (x : Fin n → ℕ) (N : ℕ) :
    SiegelColumns.coefficient Q x N (SiegelPrincipalWord.rows hm) 1 = 1 := by
  rw [← (extends_coeff Q h x N _).eqn]
  simp only [lifted,select_one,one_val,SiegelPrincipalWord.one,Matrix.det_one,
    Finset.prod_const_one]

theorem nonzero (hm : 0 < m) (h : n ≤ m) (Q : Form (Fin m) b) (x : Dominant n) :
    space Q x ≠ ⊥ := by
  apply (space Q x).ne_bot_iff.mpr
  refine ⟨_,Submodule.subset_span (Set.mem_range_self (SiegelPrincipalWord.rows hm)),?_⟩
  intro hz
  have he := congrFun hz 1
  rw [leading hm h,Pi.zero_apply] at he
  exact one_ne_zero he

end BMSZ.Theory.SiegelTableau

import CombUnipotent.Specht.DStarLift
import CombUnipotent.Specht.BBlocks
import CombUnipotent.Specht.CartanRestrictionD

/-! # Counting Proposition 8.6 before the restriction and induction reductions -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open Analysis (Kind)
open DualPart DualPart.Weyl Orbit
variable {xs : DualPart} {s : Kind}

/-- Multiplicity indices of the inducing terms, with the actual even-group
tests and both intermediate inductions of Corollary 6.15. The two names
for the diagonal at rank zero denote the same representation. -/
def CartanTerms (μ : YoungDiagram) (ys : DualPart) (s : Kind) (w : Signs) (i : Branch) : Type :=
  match s with
  | .B => BadTerms μ .B × (BAt ys .Bplus w ⊕ BAt ys .Bminus w)
  | .C => DiagonalTerms μ .C i × SelectedTerms ys .C w
  | .D => DiagonalTerms μ .D i × EvenD ys i w
  | .M => BadTerms μ .M × EvenM ys i w
  | .Cstar => CStarTerms (dPartition μ) i ys w
  | .Dstar => DStarTerms (dPartition μ) i ys w

/-- Only the residual signature must exist. There is no branch filter. -/
def CartanSum (h : DualOrbit xs (root s)) (z : Signs) (i : Branch) :=
  if Fits xs s z then
    CartanTerms (badDiagram h) (good xs s) s (reduced xs s z) i
  else Empty

def reduceCartan (h : DualOrbit xs (root s)) (z : Signs) (i : Branch)
    (hi : Exceptional xs s → i = .I) :
    CartanTerms (badDiagram h) (good xs s) s z i ≃
      BadTerms (badDiagram h) s × GoodTerms (good xs s) s z := by
  cases s with
  | B =>
    exact Equiv.prodCongr (Equiv.refl _) (Equiv.sumCongr (BEquiv _ _ (Or.inl rfl) _)
      (BEquiv _ _ (Or.inr rfl) _))
  | C => exact Equiv.prodCongr (diagonalEquiv h rfl i) (Equiv.refl _)
  | D => exact Equiv.prodCongr (diagonalEquiv h rfl i) (evenDEquiv h.good _ _)
  | M => exact Equiv.prodCongr (Equiv.refl _) (evenMEquiv _ _ _)
  | Cstar =>
    exact (Equiv.punitProd _).symm.trans
      (Equiv.prodCongr (badStarEquiv h rfl rfl) (cStarEquiv _ _ _ _))
  | Dstar =>
    exact (Equiv.punitProd _).symm.trans
      (Equiv.prodCongr (badStarEquiv h rfl rfl) (dStarEquiv i h hi z))

theorem cartanEmpty (h : DualOrbit xs (root s)) (z : Signs) (i : Branch)
    (hi : ¬ (Exceptional xs s → i = .I)) :
    IsEmpty (CartanTerms (badDiagram h) (good xs s) s z i) := by
  have ht : s = .Dstar := by
    by_contra hn
    exact hi fun he ↦ (hn he.1).elim
  subst s
  exact dStarEmpty i h hi z

def cartanReduction (h : DualOrbit xs (root s)) (z : Signs) (i : Branch) :
    CartanSum h z i ≃ Terms h z i := by
  unfold CartanSum Terms
  by_cases hf : Fits xs s z
  · rw [ite_eq_left hf]
    by_cases hi : Exceptional xs s → i = .I
    · rw [ite_eq_left (show Relevant xs s z i from ⟨hf,hi⟩)]
      exact reduceCartan h _ _ hi
    · rw [ite_eq_right (show ¬Relevant xs s z i from fun hr ↦ hi hr.2)]
      have := cartanEmpty h (reduced xs s z) i hi
      exact Equiv.equivEmpty _
  · rw [ite_eq_right hf,ite_eq_right (show ¬Relevant xs s z i from fun hr ↦ hf hr.1)]

def cartanPaintings (h : DualOrbit xs (root s)) (z : Signs) (i : Branch) :
    CartanSum h z i ≃ Coherent h z i :=
  (cartanReduction h z i).trans ((allPaths h z i).trans (Pieri.prop_8_6 h z i))

theorem cartan_finite (h : DualOrbit xs (root s)) (z : Signs) (i : Branch) :
    Finite (CartanSum h z i) := by
  by_cases hr : Relevant xs s z i
  · exact Finite.of_injective _ ((cartanPaintings h z i).trans (leviEquiv h hr)).injective
  · have : Finite (Coherent h z i) := by rw [Coherent,ite_eq_right hr]; infer_instance
    exact Finite.of_injective _ (cartanPaintings h z i).injective

theorem cartan_count (h : DualOrbit xs (root s)) (z : Signs) (i : Branch) :
    Nat.card (CartanSum h z i) = count xs s z i :=
  (Nat.card_congr (cartanReduction h z i)).trans (signed_count h z i)

theorem cartan_eval (h : DualOrbit xs (root s)) {z : Signs} (hz : Form xs s z) (i : Branch) :
    count? xs s z i = some (Nat.card (CartanSum h z i)) := by
  rw [count?,ite_eq_left ⟨h,hz⟩,cartan_count]

/-- At the zero dual orbit the six-type Cartan formula agrees with the direct
stabilizer calculation in the even group, for every positive split rank. -/
theorem cartan_split_zero {n : ℕ} (hn : 0 < n)
    (h : DualOrbit (List.replicate (2*n) 1) (root .D)) (i : Branch) (copies : ℕ) :
    Nat.card (CartanSum (s := .D) h (n,n) i) = TypeD.orbitTotal copies n := by
  rw [cartan_count]
  have he := (TypeD.zero_comparison hn copies i).1
  unfold count? at he
  split at he
  · exact Option.some.inj he
  · contradiction

end BMSZ.Counting.Wreath

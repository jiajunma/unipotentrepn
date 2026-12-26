import CombUnipotent.Cell.Direct
import CombUnipotent.Specht.DoubleCount

/-! # Which of the two actual type D representations survives -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

noncomputable section
open scoped Classical

open DualPart.Weyl Wreath Wreath.Source

variable {b : Board} {m d : ℕ → ℕ} {N r : ℕ} {P Q : Pair}

open SignedPerm Paired OAI.Saxl Diagonal Orbit DualPart

variable {n : ℕ} {μ δ : YoungDiagram} {xs : DualPart}

theorem branch_at (x : Letters n → ℤ) (i : Branch) :
    Wreath.eigen n i = if n = 0 ∨ i = branch (2*n) (negatives x)
      then parity (signOf x) else - parity (signOf x) := by
  by_cases hn : n = 0
  · subst n
    have he : signOf x = 1 := empty_signed _
    rw [Wreath.eigen,ite_eq_left (Or.inl rfl),direction_eq,he,map_one,ite_eq_left (Or.inl rfl)]
    simp
  have h := orientation_factor x
  rw [Fintype.card_fin] at h
  have he : parity (signOf x) =
      parity (alternate (Fin n)) * (branch (2*n) (negatives x)).eigen := by
    rw [h,← mul_assoc,parity_sq,one_mul]
  rw [he,Wreath.eigen]
  cases i <;> cases hj : branch (2*n) (negatives x) <;>
    simp [hn,Wreath.direction,Branch.eigen]

theorem oriented_test (p : Nat.Partition n) {x : Letters n → ℤ}
    (h : Weight (partitionTableau p) x) (i : Branch) :
    inducedMultiplicity (toEven h.nonzero) 1 (chosen p i) =
      if n = 0 ∨ i = branch (2*n) (negatives x) then 1 else 0 := by
  change (youngMetric p).stabilizerMult h.nonzero (Wreath.eigen n i) = _
  rw [branch_at x]
  split
  · exact (choose_branch (youngMetric p) h).1
  · exact (choose_branch (youngMetric p) h).2

theorem from_opposites {x : Letters n → ℤ}
    (h : ∃ f : (Letters n × Bool) ≃ ↥δ.cells, ∀ a b,
      stringWeight (f (a,b)) = if b then -x a else x a) : IsSpectrum 0 x δ := by
  obtain ⟨e,he⟩ := h
  intro z
  rw [standard_freq,show (if z = 0 then 0 else 0 : ℕ) = 0 by simp,add_zero]
  unfold freq
  rw [← sum_add_distrib]
  conv_rhs => rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp [he,neg_eq_iff_eq_neg,add_comm]

/-- The multiplicities inside a diagonal restriction. Rank zero has
one label. The spectrum and the number of negative entries specify
which representative of the infinitesimal character is being used. -/
def SplitAt (c : Component) (δ P : YoungDiagram) (r : ℕ) (j : Branch) : Prop :=
  ∃ (x : Letters P.card → ℤ) (hx : ∀ a, x a ≠ 0),
    IsSpectrum 0 x δ ∧ negatives x = r ∧
    ∀ i, (if c.test (P,P) then inducedMultiplicity (toEven hx) 1 (chosen (part P) i) else 0) =
      if P.card = 0 ∨ i = j then 1 else 0

theorem split_at {c : Component} {P : YoungDiagram} (ht : c.test (P,P))
    (hd : Repeated μ δ) (hh : Halves μ P) (e : Letters P.card → Bool) :
    SplitAt c δ P #(univ.filter fun a ↦ e a = true)
      (branch (2*P.card) #(univ.filter fun a ↦ e a = true)) := by
  let p := part P
  have he : Halves μ (partitionDiagram p) := by rw [show partitionDiagram p = P from part_eq _]; exact hh
  let t := partitionTableau p
  have hw := signed_weight t he e
  refine ⟨signed t he e,hw.nonzero,from_opposites (full_weight t he hd e),Diagonal.signed_count t he e,
    fun i ↦ ?_⟩
  rw [ite_eq_left ht,oriented_test p hw,Diagonal.signed_count]

open Analysis (Kind)
variable {s : Kind}

theorem badSplit (h : DualOrbit xs (root s)) (ho : Bad.odd s = false)
    (e : Letters (Bad.shapes (badDiagram h)).1.card → Bool) :
    SplitAt (Bpart xs s) (diagram (glRaw [] (bad xs s)) (glRaw_sorted _ _))
      (Bad.shapes (badDiagram h)).1 #(univ.filter fun a ↦ e a = true)
      (branch (nb xs s) #(univ.filter fun a ↦ e a = true)) := by
  have hd := (Bad.even_half (Bad.uniform h.gl_sorted (Bad.valid_gl h)) ho)
  have hr : 2*(Bad.shapes (badDiagram h)).1.card = nb xs s :=
    hd.2.trans (card_diagram h.gl_sorted)
  have ht : (Bpart xs s).count (Bad.shapes (badDiagram h)) = 1 :=
    (bad_mult h.gl_sorted (Bad.valid_gl h) _).trans (ite_eq_left rfl)
  have he : ((Bad.shapes (badDiagram h)).1,(Bad.shapes (badDiagram h)).1) =
      Bad.shapes (badDiagram h) := Prod.ext rfl hd.1
  rw [← hr]
  apply split_at _ (repeated_all h.gl_sorted) (bad_halves h ho)
  rw [he]
  exact Component.count_one _ _ ht

theorem metaSplit (h : OrbitInput xs .M) (hp : primitivePairs xs .M = ∅) :
    SplitAt (goodComponent xs .M) (diagram xs h.sorted) (shapes xs .M ∅).1 0
      (goodBranch xs) := by
  have ht : (goodComponent xs .M).count (shapes xs .M ∅) = 1 :=
    (good_mult h _).trans (ite_eq_left ⟨trivialSelection _ _,rfl⟩)
  have he : ((shapes xs .M ∅).1,(shapes xs .M ∅).1) = shapes xs .M ∅ :=
    Prod.ext rfl ((diagonal_M h.parity (trivialSelection _ _).prop).mpr hp)
  have ha : (goodComponent xs .M).test ((shapes xs .M ∅).1,(shapes xs .M ∅).1) :=
    he.symm ▸ Component.count_one _ _ ht
  simpa [goodBranch,equal_rank h hp] using
    split_at ha (meta_repeat h hp) (meta_halves h) (fun _ ↦ false)

end

end BMSZ.Counting.Symbols

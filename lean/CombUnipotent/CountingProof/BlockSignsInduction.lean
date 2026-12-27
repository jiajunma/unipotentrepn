import CombUnipotent.CountingProof.BlockSignsOrder

/-! # Counting 9.3 from the split Cartan factorization

The map `finiteP` is the combinatorial part of the map 𝒫 on page 62.
The identification of representations with GL labels, the irreducibility
assertion, the identity with the Vogan composition and the upper bound on
the target are separate inputs.
-/

noncomputable section
namespace BMSZ.Counting.BlockSigns
open Analysis (Kind)
open Orbit TypeA

variable {xs : DualPart} {s : Kind} {μ : YoungDiagram}

/-- The GL parameters are real paintings, restricted to all dots in the
quaternionic cases. -/
def underlying (μ : YoungDiagram) (s : Kind) : Bad.PAP μ s ↪ AR μ := by
  unfold Bad.PAP
  split
  · exact Function.Embedding.refl _
  · exact ⟨Subtype.val,Subtype.val_injective⟩

theorem underlying_gl (hu : Bad.Uniform μ s) (hf : Bad.free s = true)
    (t : Bad.Paint μ s) :
    underlying μ s (Bad.glEquiv hu t) = Bad.realEquiv hu hf t := by
  cases s <;> first | rfl | contradiction

theorem sum_lengths (xs : DualPart) : ∑ j, xs.get j = xs.sum := by
  rw [← List.sum_ofFn,List.ofFn_get]

/-- The bit is true for the determinant sign character. -/
def labels (h : DualOrbit xs (root s)) (a : Bad.PAP (badDiagram h) s) :
    Fin (bad xs s).length → Bool :=
  chars (hs := h.gl_sorted) (underlying _ s a)

theorem labels_bottom (h : DualOrbit xs (root s)) (hf : Bad.free s = true)
    (t : Bad.Paint (badDiagram h) s) (j : Fin (bad xs s).length) :
    labels h (Bad.glEquiv (Bad.uniform h.gl_sorted (Bad.valid_gl h)) t) j = true ↔
    t.val.1.D.paint ((Bad.half (badDiagram h) true).colLen j.val - 1) j.val = .d := by
  have hu : Bad.Uniform (badDiagram h) s := Bad.uniform h.gl_sorted (Bad.valid_gl h)
  change (underlying (badDiagram h) s (Bad.glEquiv hu t)).sign j.val = true ↔ _
  rw [underlying_gl hu hf, AR.sign, decide_eq_true_eq]
  exact (Bad.bottom_iff hu hf t j.val).symm

def numbering (h : DualOrbit xs (root s)) (a : Bad.PAP (badDiagram h) s) :
    Coords (bad xs s).get ≃ Fin (nb xs s) :=
  arrange (sum_lengths (bad xs s)) (labels h a)

/-- The character δ and the ordered strings ν of the proof of 9.3. -/
def splitParam (h : DualOrbit xs (root s)) (a : Bad.PAP (badDiagram h) s) :
    Param (Fin (nb xs s)) :=
  parameter (labels h a) (numbering h a)

theorem split_δ (h : DualOrbit xs (root s)) (a : Bad.PAP (badDiagram h) s)
    (i : Fin (nb xs s)) :
    (splitParam h a).δ i = decide (trivialRank (bad xs s).get (labels h a) ≤ i.val) :=
  arrange_δ (sum_lengths (bad xs s)) (labels h a) i

theorem split_ν (h : DualOrbit xs (root s)) (a : Bad.PAP (badDiagram h) s)
    (j : Fin (bad xs s).length) :
    ∃ r : ℕ, ∀ i : Fin ((bad xs s).get j),
      (numbering h a ⟨j,i⟩).val = r + i.val ∧
      (splitParam h a).ν (numbering h a ⟨j,i⟩) =
        (((bad xs s).get j : ℂ) - 1 - 2 * (i.val : ℂ)) / 2 :=
  arrange_ν (sum_lengths (bad xs s)) (labels h a) j

/-- Recover the sign of any GL factor from two invariant masses. -/
theorem split_recover (h : DualOrbit xs (root s)) (a : Bad.PAP (badDiagram h) s)
    (j : Fin (bad xs s).length) :
    let k := (bad xs s).get j - 1
    labels h a j = true ↔
      mass (splitParam h a) true (k+2) + 2 * (suffix (bad xs s) j).card ≤
        mass (splitParam h a) true k := by
  have hp : 0 < (bad xs s).get j := (h.gl _ (List.get_mem _ _)).1
  exact chars_mass (hs := h.gl_sorted) (underlying _ s a) (numbering h a) j
    (Nat.sub_add_cancel hp).symm

def finiteP (h : DualOrbit xs (root s)) (W : Subgroup (SignedPerm (Fin (nb xs s))))
    (a : Bad.PAP (badDiagram h) s) : Quotient (orbitRel W) :=
  orbit W (splitParam h a)

theorem finiteP_injective (h : DualOrbit xs (root s))
    (W : Subgroup (SignedPerm (Fin (nb xs s)))) : Function.Injective (finiteP h W) := by
  intro a b he
  apply (underlying _ s).injective
  exact recover_painting (hs := h.gl_sorted) (l := numbering h a) (r := numbering h b)
    (W := W) he

/-- Equality for an arbitrary ordering of the same GL blocks. -/
theorem finiteP_eq_iff (h : DualOrbit xs (root s))
    {W : Subgroup (SignedPerm (Fin (nb xs s)))} (hw : ∀ p, SignedPerm.permute p ∈ W)
    {J : Type*} [Fintype J] {n : J → ℕ} (hn : ∀ j, 0 < n j)
    (a : Bad.PAP (badDiagram h) s) (σ : J → Bool) (e : Coords n ≃ Fin (nb xs s)) :
    finiteP h W a = orbit W (parameter σ e) ↔
      ∀ b l, (blocks (bad xs s).get (labels h a) b l).card =
        (blocks n σ b l).card :=
  orbit_iff_blocks hw (fun j ↦ (h.gl _ (List.get_mem _ j)).1) hn

theorem split_D (h : DualOrbit xs (root .D))
    (a b : Bad.PAP (badDiagram (s := .D) h) .D)
    (e : Coords (bad xs .D).get ≃ Fin (nb xs .D)) :
    finiteP h (SignedPerm.even _) a =
      orbit (SignedPerm.even _) (parameter (labels h b) e) ↔ a = b := by
  rw [show finiteP h (SignedPerm.even _) a =
      orbit (SignedPerm.even _) (parameter (labels h a) (numbering h a)) from rfl]
  exact (orbit_iff_painting (hs := h.gl_sorted) (a := underlying _ .D a)
    (b := underlying _ .D b) (l := numbering h a) (r := e)
    (W := SignedPerm.even _) (fun p ↦ SignedPerm.mem_even.mpr
      (SignedPerm.parity_permute p))).trans (underlying _ .D).injective.eq_iff

theorem paintings_injective (h : DualOrbit xs (root s))
    (W : Subgroup (SignedPerm (Fin (nb xs s)))) :
    Function.Injective (finiteP h W ∘ Bad.glEquiv (Bad.uniform h.gl_sorted (Bad.valid_gl h))) :=
  (finiteP_injective h W).comp (Equiv.injective _)

variable {H U T : Type*}

/-- Identification with X ∘ 𝒫 and Vogan's injectivity now suffice for (9.3).
The forgetful map from the target to the ambient representation set may be
arbitrary. -/
theorem factor_injective (h : DualOrbit xs (root s))
    (W : Subgroup (SignedPerm (Fin (nb xs s))))
    (l : H ≃ Bad.PAP (badDiagram h) s) (ind : H → U) (view : U → T)
    (X : Quotient (orbitRel W) → T) (hx : Function.Injective X)
    (hf : ∀ a, view (ind a) = X (finiteP h W (l a))) :
    Function.Injective ind := by
  intro a b he
  apply l.injective
  apply finiteP_injective h W
  apply hx
  rw [← hf,← hf,he]

theorem prop_9_3_cartan [Finite H] [Finite U] (h : DualOrbit xs (root s))
    (W : Subgroup (SignedPerm (Fin (nb xs s))))
    (l : H ≃ Bad.PAP (badDiagram h) s) (ind : H → U) (view : U → T)
    (X : Quotient (orbitRel W) → T) (hx : Function.Injective X)
    (hf : ∀ a, view (ind a) = X (finiteP h W (l a)))
    (upper : Nat.card U ≤ Nat.card (Bad.Paint (badDiagram h) s)) :
    Function.Bijective ind :=
  prop_9_3 h ind (factor_injective h W l ind view X hx hf) (Nat.card_congr l) upper

/-- The last case on page 62 needs no split Cartan argument. -/
theorem prop_9_3_quaternionic [Finite H] [Finite U] (h : DualOrbit xs (root s))
    (hq : quaternionic s) (l : H ≃ Bad.PAP (badDiagram h) s) (ind : H → U)
    (upper : Nat.card U ≤ Nat.card (Bad.Paint (badDiagram h) s)) :
    Function.Bijective ind := by
  have : Subsingleton (Bad.PAP (badDiagram h) s) := by
    simp only [Bad.PAP,Bad.free,hq,Bool.not_true, Bool.false_eq_true,ite_false]
    infer_instance
  exact prop_9_3 h ind (fun _ _ _ ↦ l.injective (Subsingleton.elim _ _))
    (Nat.card_congr l) upper

end BMSZ.Counting.BlockSigns

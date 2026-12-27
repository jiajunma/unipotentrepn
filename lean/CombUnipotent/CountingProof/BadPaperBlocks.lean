import CombUnipotent.CountingProof.BadPaperFibres
import CombUnipotent.CountingProof.BlockSignsInduction

/-! # Literal bad paintings and the split Cartan parameters in Counting 9.3 -/

noncomputable section
namespace BMSZ.Counting.BlockSigns
open Analysis (Kind)
open Orbit TypeA TypeA.Paper

variable {xs : DualPart} {s : Kind} {μ : YoungDiagram}

theorem glBoxes_extend (g : PAPGL (quaternionic s) μ) :
    (underlying μ s (Bad.glBoxes μ s g)).val = extend g.val := by cases s <;> rfl

theorem column_pos (h : DualOrbit xs (root s)) (j : Fin (bad xs s).length) :
    0 < (badDiagram h).colLen j.val := by
  rw [show (badDiagram h).colLen j.val = (bad xs s).get j from column_get h.gl_sorted j]
  exact (h.gl _ (List.get_mem _ _)).1

theorem labels_glBoxes (h : DualOrbit xs (root s))
    (g : PAPGL (quaternionic s) (badDiagram h)) (j : Fin (bad xs s).length) :
    labels h (Bad.glBoxes _ s g) j = true ↔
      g.val (Bad.bottomBox _ j.val (column_pos h j)) = .d := by
  change (underlying (badDiagram h) s (Bad.glBoxes (badDiagram h) s g)).sign j.val = true ↔ _
  rw [AR.sign,decide_eq_true_eq,glBoxes_extend,Bad.extend_bottom _ _ (column_pos h j)]

def fromBoxes (h : DualOrbit xs (root s)) (x : Bad.Printed (badDiagram h) s) :
    Bad.PAP (badDiagram h) s :=
  Bad.glBoxes _ s (Bad.printedGL
    (show Bad.Uniform (badDiagram h) s from Bad.uniform h.gl_sorted (Bad.valid_gl h)) x)

theorem labels_fromBoxes (h : DualOrbit xs (root s)) (hf : Bad.free s = true)
    (x : Bad.Printed (badDiagram h) s) (j : Fin (bad xs s).length) :
    labels h (fromBoxes h x) j = true ↔
      x.1.val (Bad.bottomBox _ j.val (Bad.left_pos _ (column_pos h j))) = .d := by
  rw [fromBoxes,labels_glBoxes]
  exact (Bad.printedGL_bottom _ hf x _ (column_pos h j)).symm

/-- The image in the orbit set still reads the same signs on the larger
domain defined by the three printed bullets. -/
theorem orbit_fromBoxes_iff (h : DualOrbit xs (root s))
    (W : Subgroup (SignedPerm (Fin (nb xs s)))) (x y : Bad.Printed (badDiagram h) s) :
    finiteP h W (fromBoxes h x) = finiteP h W (fromBoxes h y) ↔
      Bad.firstStrip x = Bad.firstStrip y := by
  simp only [(finiteP_injective h W).eq_iff,fromBoxes,(Bad.glBoxes _ s).injective.eq_iff]
  exact Bad.printedGL_eq_iff _ x y

theorem badDiagram_empty_iff (h : DualOrbit xs (root s)) :
    badDiagram h = ⊥ ↔ bad xs s = [] := by
  rw [Bad.empty_iff_cols]
  constructor
  · intro he
    by_contra hn
    let j : Fin (bad xs s).length := ⟨0,List.length_pos_iff.mpr hn⟩
    exact (column_pos h j).ne' (he _)
  · intro he j
    rw [show (badDiagram h).colLen j = (bad xs s).getD j 0 from column_diagram h.gl_sorted j,
      he]
    rfl

theorem printed_orbit_injective_iff (h : DualOrbit xs (root s))
    (W : Subgroup (SignedPerm (Fin (nb xs s)))) :
    Function.Injective (finiteP h W ∘ fromBoxes h) ↔ bad xs s = [] ∨ quaternionic s := by
  have hu : Bad.Uniform (badDiagram h) s := Bad.uniform h.gl_sorted (Bad.valid_gl h)
  rw [← badDiagram_empty_iff h,← Bad.printedGL_injective_iff hu]
  simp only [Function.Injective,Function.comp_apply,orbit_fromBoxes_iff,Bad.printedGL_eq_iff]

theorem corrected_orbit_injective (h : DualOrbit xs (root s))
    (W : Subgroup (SignedPerm (Fin (nb xs s)))) :
    Function.Injective (fun x : Bad.Corrected (badDiagram h) s ↦ finiteP h W (fromBoxes h x.val)) := by
  intro x y he
  have hu : Bad.Uniform (badDiagram h) s := Bad.uniform h.gl_sorted (Bad.valid_gl h)
  apply (Bad.correctedGL hu).injective
  rw [← Bad.printedGL_val,← Bad.printedGL_val]
  exact (Bad.glBoxes _ s).injective ((finiteP_injective h W) he)

end BMSZ.Counting.BlockSigns

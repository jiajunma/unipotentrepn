import CombUnipotent.CountingProof.QuaternionicPaperColumns
import CombUnipotent.CountingProof.QuaternionicFixed

/-! # Original orbit inputs, selections and fixed signatures

Counting allows a disjoint union over the primitive subsets. Construction
keeps the empty subset in the two quaternionic types. Both presentations
give the same computed cycle map.
-/

namespace BMSZ.Counting.Pieri
open Quaternionic DualPart Orbit
variable {xs : DualPart} {w : PPSet}

abbrev OriginalC (xs : DualPart) (w : PPSet) := PaperC (L xs .C w) (R xs .C w)
abbrev OriginalD (xs : DualPart) (w : PPSet) := PaperD (L xs .D w) (R xs .D w)

def columnsC (h : OrbitInput xs .C) (w : PPSet) : OriginalC xs w ≃ paintC xs w :=
  paperC (boundsC h w).1 (boundsC h w).2

def columnsD (h : OrbitInput xs .D) (w : PPSet) : OriginalD xs w ≃ paintD xs w :=
  paperD (boundsD h w).1 (boundsD h w).2

theorem columnsC_sign (h : OrbitInput xs .C) (a : OriginalC xs w) :
    (columnsC h w a).sign = cellSignC a := paperC_sign (boundsC h w).1 (boundsC h w).2 a

theorem columnsD_sign (h : OrbitInput xs .D) (a : OriginalD xs w) :
    (columnsD h w a).signature = cellSignD a := paperD_sign (boundsD h w).1 (boundsD h w).2 a

/-- Counting 10.1 on cell paintings, before any selection is discarded. -/
theorem paper_selection_C (h : OrbitInput xs .C) (hw : w ∈ selections xs .C)
    (a : OriginalC xs w) : w = ∅ := empty_C h hw (columnsC h w a)

theorem paper_selection_D (h : OrbitInput xs .D) (hw : w ∈ selections xs .D)
    (a : OriginalD xs w) : w = ∅ := empty_D h hw (columnsD h w a)

abbrev AllPaperC (xs : DualPart) := Σ w : Selection xs .C, OriginalC xs w.val
abbrev AllPaperD (xs : DualPart) := Σ w : Selection xs .D, OriginalD xs w.val

def selectedC (h : OrbitInput xs .C) : AllPaperC xs ≃ ExtC xs :=
  Equiv.sigmaCongrRight (fun w : Selection xs .C ↦ columnsC h w.val)

def selectedD (h : OrbitInput xs .D) : AllPaperD xs ≃ ExtD xs :=
  Equiv.sigmaCongrRight (fun w : Selection xs .D ↦ columnsD h w.val)

/-- Counting (2.17) on a prescribed real form, with all primitive subsets. -/
def selectedCAt (h : OrbitInput xs .C) (z : Signs) :
    {t : AllPaperC xs // cellSignC t.2 = z} ≃ {u : ExtC xs // u.2.sign = z} :=
  (selectedC h).subtypeEquiv fun t ↦
    (congrArg (· = z) (columnsC_sign h t.2)).symm.to_iff

def selectedDAt (h : OrbitInput xs .D) (z : Signs) :
    {t : AllPaperD xs // cellSignD t.2 = z} ≃ {u : ExtD xs // u.2.signature = z} :=
  (selectedD h).subtypeEquiv fun t ↦
    (congrArg (· = z) (columnsD_sign h t.2)).symm.to_iff

/-- Construction (3.8) uses precisely the paintings of the empty component. -/
def constructionC (h : OrbitInput xs .C) : OriginalC xs ∅ ≃ ExtC xs :=
  (columnsC h ∅).trans (reduceSelection (dp := xs) (γ := .C) (paintC xs) (empty_C h)).symm

def constructionD (h : OrbitInput xs .D) : OriginalD xs ∅ ≃ ExtD xs :=
  (columnsD h ∅).trans (reduceSelection (dp := xs) (γ := .D) (paintD xs) (empty_D h)).symm

/-- The computed correspondence on actual painted cells. -/
theorem constructionC_cycle (h : OrbitInput xs .C) :
    Corresponds .Cstar (bvCols xs .C) (rowsOfC h ∘ constructionC h) cellSignC := by
  have ha := (fixed_C h).transport (constructionC h)
  rwa [show (fun t : ExtC xs ↦ t.2.sign) ∘ constructionC h = cellSignC from
    funext (fun a ↦ columnsC_sign h a)] at ha

theorem constructionD_cycle (h : OrbitInput xs .D) :
    Corresponds .Dstar (bvCols xs .D) (rowsOfD h ∘ constructionD h) cellSignD := by
  have ha := (fixed_D h).transport (constructionD h)
  rwa [show (fun t : ExtD xs ↦ t.2.signature) ∘ constructionD h = cellSignD from
    funext (fun a ↦ columnsD_sign h a)] at ha

end BMSZ.Counting.Pieri

import CombUnipotent.Howe.OneLine

/-!
# The actual first row inside the oscillator

The initial character and the optional determinant act on the source.
The post-lift character multiplies the target action on the image.
The section is inverse there to the projection restricted to tensors
with first coordinate 1.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters


open Analysis (pureTensor)
open Analysis.SectionTen
attribute [local instance] Two.model_poly Analysis.CompletedTensor.polynormable
  Analysis.QuotientDual.polynormable_quotient

variable (P : Choices) {xs : DualPart} {x : ℕ} (p : Paint (x :: xs))

theorem initial_label (b : Paint [x]) :
    ∃ χ : UnitaryCharacter (SourceGroup b).G,
      InitialCharacter (S := SourceGroup b) χ ∧
      row P b.tail = tag b.kind.dual b.tail.sign (label (GLUnitary.line χ.val)) := by
  unfold SourceGroup
  rw [← b.dual]
  exact ⟨first b.tail,origin_correct _ _,rfl⟩

variable (Q : SchrödingerPair (TargetGroup p) (SourceGroup p))
  (χ : UnitaryCharacter (SourceGroup p).G)
  (e : row P p.tail = tag p.kind.dual p.tail.sign (label (GLUnitary.line χ.val)))

def scalarProjection : Model Q.dim →L[ℂ] (row_rep P p).V :=
  letI : PolynormableSpace ℂ (GLUnitary.line χ.val).V := inferInstanceAs (PolynormableSpace ℂ ℂ)
  (rowProjection P p Q (line_cw _ χ) e).comp (Analysis.CompletedTensor.fixedLeft (1 : ℂ))

theorem input_scalar (g : (SourceGroup p).G) :
    inputAction p (GLUnitary.line χ.val) g (1 : ℂ) = (pre p).val g * χ.val g := by
  change (pre p).val g * (χ.val g * (1 : ℂ)) = _
  rw [mul_one]

variable [CompactSpace (SourceGroup p).G]

theorem scalar_model :
    ∃ j : (row_rep P p).V →L[ℂ] Model Q.dim,
      Function.RightInverse j (scalarProjection P p Q χ e) ∧
      Set.range j = {u | ∀ k, ((pre p).val k * χ.val k) • Q.sourceOperators k u = u} ∧
      ∀ g y, j ((row_rep P p).act g y) =
        (post p).val g • (Analysis.Symplectic.target Q.ω).act g (j y) := by
  let a := line_cw (cover p.kind.dual p.tail.sign) χ
  have := a.poly
  let m := comparison P p Q a e
  let f := equivalence m
  obtain ⟨i,hi,hr,he⟩ := Q.scalar_split (a.twist (pre p)) (input_scalar p χ)
  refine ⟨i.comp f.symm.toContinuousLinearMap,fun y ↦ ?_,?_,fun g y ↦ ?_⟩
  · erw [scalarProjection,ContinuousLinearMap.comp_apply,Analysis.CompletedTensor.fixedLeft_apply]
    change f ((differences Q.ω (inputAction p (GLUnitary.line χ.val))).mkQ
      (pureTensor (1 : ℂ) (i (f.symm y)))) = y
    exact (congrArg f (hi (f.symm y))).trans (f.apply_symm_apply y)
  · change Set.range (i ∘ f.symm) = _
    erw [Set.range_comp,f.symm.surjective.range_eq,Set.image_univ,hr]
  · obtain ⟨v,rfl⟩ := f.surjective y
    have h : (row_rep P p).act g (f v) = f ((calculation p Q (GLUnitary.line χ.val)).act g v) :=
      (m.intertwines g v).symm
    change i (f.symm ((row_rep P p).act g (f v))) =
      (post p).val g • (Analysis.Symplectic.target Q.ω).act g (i (f.symm (f v)))
    rw [h,f.symm_apply_apply,f.symm_apply_apply]
    change i ((post p).val g • full Q.ω (inputAction p (GLUnitary.line χ.val)) g v) = _
    erw [map_smul,he]

end BMSZ.Howe.SmoothTower

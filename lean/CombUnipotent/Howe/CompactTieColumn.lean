import CombUnipotent.Howe.CompactDefinite
import CombUnipotent.Howe.RankOneImage

/-!
# A retraction on the vacuum column at every compact tie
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


open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul

theorem split_from_fixed {G : Type} [Group G] {X : Theory.Action G}
    {F : Type} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [SeparatingDual ℂ F] (s : X.Simple) (f : X.V →L[ℂ] F)
    {x : X.V} (h : ∀ g, X.act g x = x) (hn : f x ≠ 0) :
    ∃ R : F →L[ℂ] X.V, ∀ y, R (f y) = y := by
  obtain ⟨L,hL⟩ := SeparatingDual.exists_eq_one (R := ℂ) hn
  let R := L.smulRight x
  let T := R.comp f - ContinuousLinearMap.id ℂ X.V
  have ht : orbit (operators X) x ≤ T.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    change L (f (X.act g x)) • x - X.act g x = 0
    rw [h,hL,one_smul,sub_self]
  have hx := (orbit (operators X) x).topologicalClosure_minimal ht T.isClosed_ker
  rw [simple_orbit (operators X) s.2 (show x ≠ 0 from fun e ↦ hn (by rw [e,map_zero]))] at hx
  exact ⟨R,fun y ↦ sub_eq_zero.mp (hx (show y ∈ (⊤ : Submodule ℂ X.V) from Submodule.mem_top))⟩

variable {x : ℕ} {xs : DualPart} (P : Choices) (p : Paint (x :: x :: xs))
  [CompactSpace (SourceGroup p).G]

theorem compact_tie_column (hm : p.kind = .C ∨ p.kind = .M)
    (Q : SchrödingerPair (TargetGroup p) (SourceGroup p)) :
    letI := (tail_smooth P p).poly
    ∃ R : (row_rep P p).V →L[ℂ] (prior P p).V,
      ∀ y, R (rowProjection P p Q (tail_smooth P p) (tail_label P p)
        (pureTensor y (Vacuum.vector Q.dim))) = y := by
  have := (tail_smooth P p).poly
  have hr : PolynormableSpace ℂ (row_rep P p).V := (row_smooth P p).poly
  have := Moment.separating (X := (row_rep P p).V)
  have h : ¬Two.unitaryGrade (SourceGroup p).sig.kind := by
    rw [source_kind]
    rcases hm with hm | hm <;> rw [hm] <;> simp [Kind.dual,Two.unitaryGrade]
  obtain ⟨y,hy,hf⟩ := compact_tie_fixed P p hm
  let f := rowProjection P p Q (tail_smooth P p) (tail_label P p)
  have st := (passes_full P p.tail (compact_tail_passes p)).1
  have s : (beforeAction p (prior P p)).Simple :=
    (simple_twist (pre p)).mpr ((prior_simple P p).mpr st)
  have hn : f (pureTensor y (Vacuum.vector Q.dim)) ≠ 0 := by
    intro hz
    let m := comparison P p Q (tail_smooth P p) (tail_label P p)
    apply Q.compact_vacuum_pure ((tail_smooth P p).twist (pre p)) h hy hf
    apply m.top.injective
    exact hz.trans (map_zero m.f).symm
  exact split_from_fixed s (f.comp (CompletedTensor.fixedRight (E := (prior P p).V) (Vacuum.vector Q.dim)))
    (x := y) hf hn

end BMSZ.Howe.SmoothTower

import CombUnipotent.Theory.JAMSDirections
import CombUnipotent.Analysis.IntegralGradedAverages

/-! # Uniqueness of each tangent matrix and of the scalar derivatives on all vectors -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis

theorem path_matrix_unique {n : ℕ} (p : ℝ → Mat n) {x y : Mat n} (hx : ∀ i j, HasDerivAt (fun t ↦ p
    t i j) (x i j) 0) (hy : ∀ i j, HasDerivAt (fun t ↦ p t i j) (y i j) 0) :
    x = y := by
  apply Matrix.ext
  intro i j
  exact (hx i j).unique (hy i j)

theorem path_derivative {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {f : Family} {m : G → Mat
    n} {X : Action G} {d : f.U n →ₐ[ℂ] Module.End ℂ X.V} (hd : Differentiates m X d) (c : ℝ → G)
    (hc : OpenCell.Compact.Direction c) (x : f.Lie n) (hx : ∀ i j, HasDerivAt (fun t ↦ m (c t) i j)
    (x.val i j) 0) (v : X.V) (L : X.V →L[ℂ] ℂ) :
    HasDerivAt (fun t ↦ L (X.act (c t) v)) (L (linearGenerator X d x v)) 0 := by
  obtain ⟨y, hy, hv⟩ := hd c hc
  have hyx : y = x := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    exact (hy i j).unique (hx i j)
  subst x
  exact hv v L

theorem weak_derivative_unique {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} (X : Action G)
    [PolynormableSpace ℂ X.V] (p : ℝ → X.V) {x y : X.V} (hx : ∀ L : X.V →L[ℂ] ℂ, HasDerivAt (fun t
    ↦ L (p t)) (L x) 0) (hy : ∀ L : X.V →L[ℂ] ℂ, HasDerivAt (fun t ↦ L (p t)) (L y) 0) :
    x = y := by
  letI : SeparatingDual ℂ X.V := BMSZ.Analysis.SectionTen.Moment.separating
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  exact (hx L).unique (hy L)

theorem generator_ext {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {f : Family} {m : G → Mat
    n} {X : Action G} {d e : f.U n →ₐ[ℂ] Module.End ℂ X.V} (h : linearGenerator X d =
    linearGenerator X e) :
    d = e := by
  apply UniversalEnvelopingAlgebra.hom_ext
  refine LieHom.ext fun x ↦ ?_
  exact DFunLike.congr_fun h x

theorem directions_bound {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {f : Family} {m : G →
    Mat n} {X : Action G} {d : f.U n →ₐ[ℂ] Module.End ℂ X.V} (hd : Differentiates m X d) {a : Mat
    n} (ha : a ∈ directions m) :
    ∃ x : f.Lie n, x.val = a := by
  rcases ha with ⟨c, hc, ha⟩
  rcases hd c hc with ⟨x, hx, _⟩
  refine ⟨x, Matrix.ext fun i j ↦ ?_⟩
  exact (hx i j).unique (ha i j)

end BMSZ.Theory.Paper.JAMS.Family

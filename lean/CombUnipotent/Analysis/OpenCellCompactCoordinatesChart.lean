import CombUnipotent.Analysis.OpenCellCompactCoordinatesHom

/-! # Lifted product coordinates on the source of the block embeddings -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open scoped InnerProductSpace
open Symplectic.Two
open OpenCell Induction Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)
variable {s : Kind} {xs : DualPart} {q : Signs}
  {S₀ : Type*} [Group S₀] {η : S₀ →* U.G} {m₀ : A.G →* U.G}
  {Z I V : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [AddCommGroup V] [Module ℂ V]
  {Q : Gram.Parabolic m₀ η U.native.K.subtype} {Y : Gram.Witt Q A₀ B₀ Z}
  (W : Diagonal.Forms Y T I) (M : Hyperbolic.Space W.b)
  (hj : ∀ x, ∃ y, M.R (Y.j x) = Y.j y) (E : (W.planeDatum M hj).Paper V)
  {P : Subgroup R.G}
namespace Family
variable (F : Family A U R s xs q) (k : Cases s xs)
  (D₀ : Diagonal Y P T F.j F.ι)

namespace SplitCoordinates
variable {C C' C₀ W F k} (a : F.SplitCoordinates C C' C₀ W k)
open Cayley OneParam Filter
attribute [local instance] locally
variable (hd : ∀ x y, W.d x y = M.form x y) {G₀ : Type*} [Group G₀]
  {i₁ : G₀ →* A.G} {j₁ : G₀ →* U.native.K}
  (hY : Stabilizers Y i₁ j₁)

def form := (W.smallForm M).compl₁₂ Y.j.toLinearMap Y.j.toLinearMap

include hd in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
theorem form_eq (x y) : form (W := W) M x y = W.u x y := by
  change W.smallForm M (Y.j x) (Y.j y) = _
  rw [W.small_apply M hd]
  simpa using W.split x y 0 0

include hd D₀ in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
theorem left_preserves (g : A.G) : Cayley.group (form (W := W) M) W.a (A₀ g) := by
  constructor
  · intro x y
    have h := W.preserve (F.j g) (x,0) (y,0)
    rw [D₀.left,D₀.left] at h
    rw [form_eq M hd,form_eq M hd]
    exact sub_right_injective h
  · intro n x
    have h := W.commute n (F.j g) (x,0)
    rw [D₀.left,D₀.left] at h
    exact congrArg Prod.fst h

include a hd D₀ hj hY in
omit [FiniteDimensional ℝ Z] in
theorem source_chart :
    ∃ u : lie (form (W := W) M) W.a → A.G, Extension.Product {d | OpenCell.Compact.Direction d} u ∧
      Nonempty (Extension.MatrixFrame A₀ u) := by
  have hk := C.finite (F.phase k).source
  have hA := proper_matrix A₀ C.cont
    (closed_middle Y hY (W.closed_right M hj hd D₀ a.image)) hk.isCompact
  apply full_chart A₀ (lie (form (W := W) M) W.a) hk _ hA
  · have ht : Tendsto A₀ (𝓝 1) (𝓝 1) := by simpa using hA.continuous.tendsto 1
    filter_upwards [ht.eventually near_read] with g hg
    exact group_back _ _ _ (left_preserves M D₀ hd g) hg.1
  · intro X hX t
    have h := exp_preserves _ _ X hX t
    let L := NormedSpace.exp (t • X)
    let e := LinearEquiv.ofBijective L.toLinearMap (exp_bijective (t • X))
    have he : C.Forms W.u W.a := by
      obtain ⟨n,hn,_⟩ := a.imag
      obtain ⟨j,hj,_⟩ := a.real
      exact ⟨a.source,⟨n,hn⟩,j,hj⟩
    obtain ⟨g,hg⟩ := C.full he e h.2 (fun x y ↦ by
      rw [← form_eq M hd,← form_eq M hd]
      exact h.1 x y)
    exact ⟨g,ContinuousLinearMap.ext hg⟩
end SplitCoordinates
end Family

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen

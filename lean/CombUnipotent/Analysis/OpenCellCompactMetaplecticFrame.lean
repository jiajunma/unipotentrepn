import CombUnipotent.Analysis.OpenCellCompactMetaplecticFaithful

/-! # Constructing a native plane from isometric defining-space data -/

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

open Symplectic.Two
open OpenCell Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)

open scoped InnerProductSpace
open OpenCell.Induction
variable {s : Kind} {xs : DualPart} {q : Signs} {m₀ : A.G →* U.G}
  {F : Family A U R s xs q} {k : Cases s xs}
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- A defining-space frame with no group embedding on the middle
summand prescribed. -/
structure NativeFrame (F : Family A U R s xs q) (k : Cases s xs)
    (Z : Type*) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] where
  j : D →ₗᵢ[ℝ] D'
  l : Z →ₗᵢ[ℝ] D'
  decomposition : ∀ x, C₀.e x =
    (C.e ((F.d k).space.e x).1,C'.e ((F.d k).space.e x).2)
  metric₁ : ∀ x y, ⟪C.e x,C.e y⟫_ℝ = (A.space.h x y).re
  metric₂ : ∀ x y, ⟪C'.e x,C'.e y⟫_ℝ = (U.space.h x y).re
  size : Module.finrank ℝ D' = Module.finrank ℝ D + 2 * Module.finrank ℝ Z
  orth : ∀ z u, ⟪l z,j u⟫_ℝ = 0
  null : ∀ z w, C'.realForm (l z) (l w) = 0
  pair : ∀ x y, C'.realForm (j x) (j y) = C.realForm x y
  middle_op : ∀ i x, C'.basic i (j x) = j (C.basic i x)
  flag_op : ∀ i z, ∃ w, C'.basic i (l z) = l w

namespace NativeFrame
variable {C C' C₀} (d : NativeFrame C C' C₀ F k Z)

def core : NativeMiddle C C' :=
  ⟨d.j,d.metric₁,d.metric₂,d.pair,d.middle_op,
    (F.d k).D'.howe.symm.d_eq.trans (F.d k).D.howe.d_eq.symm⟩

theorem exists_middle :
    ∃ m : A.G →* U.G, Continuous m ∧ Function.Injective m ∧
      (∀ g, d.core.Acts g (m g)) ∧ (A.sig.kind = .M →
        ∀ t : A.native.K, (F.phase k).target.standard.line.value (m t) =
          (F.phase k).source.standard.line.value t) := by
  apply d.core.faithful
  rw [(F.d k).src,(F.d k).tgt]

def embedding : A.G →* U.G := Classical.choose d.exists_middle

theorem continuous : Continuous d.embedding := (Classical.choose_spec d.exists_middle).1

theorem injective : Function.Injective d.embedding := (Classical.choose_spec d.exists_middle).2.1

theorem acts (g) : d.core.Acts g (d.embedding g) :=
  (Classical.choose_spec d.exists_middle).2.2.1 g

theorem phase (h : A.sig.kind = .M) (t : A.native.K) :
    (F.phase k).target.standard.line.value (d.embedding t) =
      (F.phase k).source.standard.line.value t :=
  (Classical.choose_spec d.exists_middle).2.2.2 h t

def native : NativePlane C C' C₀ F k d.embedding Z where
  j := d.j
  l := d.l
  decomposition := d.decomposition
  metric₁ := d.metric₁
  metric₂ := d.metric₂
  size := d.size
  orth := d.orth
  null := d.null
  pair := d.pair
  middle_op := d.middle_op
  flag_op := d.flag_op
  action g := (d.acts g).action
  split g := (d.acts g).split

end NativeFrame

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen

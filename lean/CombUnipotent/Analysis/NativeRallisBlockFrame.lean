import CombUnipotent.Analysis.NativeRallisBlockRow

/-! # The middle summand and its lift for a single block diagram -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests BMSZ.Analysis.SectionTen.Moment MeasureTheory QuotientDual Topology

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
variable {s : Kind} {m₀ : A.G →* U.G}
  {F : BlockRow A U R s}
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- A defining-space frame with no group embedding on the middle
summand prescribed. -/
structure BlockFrame (F : BlockRow A U R s)
    (Z : Type*) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] where
  j : D →ₗᵢ[ℝ] D'
  l : Z →ₗᵢ[ℝ] D'
  decomposition : ∀ x, C₀.e x =
    (C.e (F.d.space.e x).1,C'.e (F.d.space.e x).2)
  metric₁ : ∀ x y, ⟪C.e x,C.e y⟫_ℝ = (A.space.h x y).re
  metric₂ : ∀ x y, ⟪C'.e x,C'.e y⟫_ℝ = (U.space.h x y).re
  size : Module.finrank ℝ D' = Module.finrank ℝ D + 2 * Module.finrank ℝ Z
  orth : ∀ z u, ⟪l z,j u⟫_ℝ = 0
  null : ∀ z w, C'.realForm (l z) (l w) = 0
  pair : ∀ x y, C'.realForm (j x) (j y) = C.realForm x y
  middle_op : ∀ i x, C'.basic i (j x) = j (C.basic i x)
  flag_op : ∀ i z, ∃ w, C'.basic i (l z) = l w

/-- The middle isometry lifts to a homomorphism on the prescribed covers. -/
structure BlockPlane (F : BlockRow A U R s)
    (m₀ : A.G →* U.G) (Z : Type*) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    extends BlockFrame C C' C₀ F Z where
  action : ∀ g x, B₀ (m₀ g) (j x) = j (A₀ g x)
  split : ∀ g v, (∀ u, ⟪v,j u⟫_ℝ = 0) → B₀ (m₀ g) v = v

namespace BlockPlane
variable {C C' C₀} (p : BlockPlane C C' C₀ F m₀ Z)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] in
theorem middle (x : D) : C'.rotate (p.j x) = p.j (C.rotate x) := by
  have he : ⟪C'.rotate (p.j x),p.j (C.rotate x)⟫_ℝ = ⟪x,x⟫_ℝ :=
    (p.pair (C.rotate x) x).trans (C.rotate_metric p.metric₁ x x)
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,C'.rotate_metric p.metric₂,he,
    real_inner_comm (C'.rotate (p.j x)) (p.j (C.rotate x)),he,
    p.j.inner_map_map,p.j.inner_map_map,C.rotate_metric p.metric₁]
  ring

end BlockPlane

namespace BlockFrame
variable {C C' C₀} (d : BlockFrame C C' C₀ F Z)

def core : NativeMiddle C C' :=
  ⟨d.j,d.metric₁,d.metric₂,d.pair,d.middle_op,
    F.d.D'.howe.symm.d_eq.trans F.d.D.howe.d_eq.symm⟩

theorem exists_middle :
    ∃ m : A.G →* U.G, Continuous m ∧ Function.Injective m ∧
      (∀ g, d.core.Acts g (m g)) ∧ (A.sig.kind = .M →
        ∀ t : A.native.K, F.phase.target.standard.line.value (m t) =
          F.phase.source.standard.line.value t) := by
  apply d.core.faithful
  rw [F.d.src,F.d.tgt]

def embedding : A.G →* U.G := Classical.choose d.exists_middle

theorem continuous : Continuous d.embedding := (Classical.choose_spec d.exists_middle).1

theorem injective : Function.Injective d.embedding := (Classical.choose_spec d.exists_middle).2.1

theorem acts (g) : d.core.Acts g (d.embedding g) :=
  (Classical.choose_spec d.exists_middle).2.2.1 g

theorem phase (h : A.sig.kind = .M) (t : A.native.K) :
    F.phase.target.standard.line.value (d.embedding t) =
      F.phase.source.standard.line.value t :=
  (Classical.choose_spec d.exists_middle).2.2.2 h t

def native : BlockPlane C C' C₀ F d.embedding Z where
  toBlockFrame := d
  action g := (d.acts g).action
  split g := (d.acts g).split

end BlockFrame

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen

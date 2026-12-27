import CombUnipotent.Analysis.SphericalRootsNativePath

/-! # Changing the triangular chart without changing the rank-one inputs -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real MeasureTheory Bruhat

variable {R : Signature} {n : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B K : Subgroup G} {A : Axis G R}

/-- The simple-root data can use any of the charts with the same torus and
the same logarithmic projection. -/
structure Rewrite (C C' : Triangular.Chart B (w o)) : Prop where
  torus : ∀ t, C.axis t = C'.axis t
  projection : ∀ b, C.H b = C'.H b

theorem Germ.rewrite (E F : Germ A o) (h : Monotone (w o (height R))) :
    Rewrite (E.chart h) (F.chart h) := by
  refine ⟨fun t ↦ Subtype.ext ((E.axis h t).trans (F.axis h t).symm),fun _ ↦ rfl⟩

namespace Rewrite
variable {C C' : Triangular.Chart B (w o)} (h : Rewrite C C')

def factor (F : Factor C K) : Factor C' K where
  root := F.root
  w := F.w
  u := F.u
  cont := F.cont
  zero := F.zero
  cross := F.cross
  cross_cont := F.cross_cont
  law := F.law
  reflect t := by rw [axis,axis,← h.torus,← h.torus]; exact F.reflect t
  scale t x := by rw [← h.torus]; exact F.scale t x
  kernel := F.kernel
  factor b hb := F.factor b (by rwa [h.projection])
  normal := F.normal
  positive := by
    intro p hp
    obtain ⟨q,hq,he⟩ := F.positive p hp
    exact ⟨q,by rwa [← h.projection],he⟩

def letter (p : Letter C K) : Letter C' K where
  factor := h.factor p.factor
  slice := {
    rankOne := p.slice.rankOne
    X := p.slice.X
    lengthSq := p.slice.lengthSq
    row := p.slice.row
    metric := p.slice.metric
    base := p.slice.base
    act := p.slice.act
    iso := p.slice.iso
    scale := by
      intro b q he
      rw [← h.projection]
      exact p.slice.scale b q he
    axis := by
      intro b hb
      rw [← h.projection]
      exact p.slice.axis b hb
    decomp := p.slice.decomp
    action := p.slice.action }

omit [IsTopologicalGroup G] in
theorem dim (ps : List (Letter C K)) :
    Raw.dim (ps.map h.letter) = Raw.dim ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (· + (p.factor.root.m + p.factor.root.n)) ih

omit [IsTopologicalGroup G] in
theorem eval (ps : List (Letter C K)) (x : Coord (Raw.dim (ps.map h.letter))) :
    Raw.eval (ps.map h.letter) x = Raw.eval ps (Raw.resize (h.dim ps) x) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    exact Raw.append_eq (Raw.eval (ps.map h.letter)) (Raw.eval ps)
      (fun y ↦ (p.factor.w : G) * p.factor.u y) (h.dim ps) ih x

end Rewrite
end BMSZ.Analysis.Positive.ClassicalRoots

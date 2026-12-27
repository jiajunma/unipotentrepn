import CombUnipotent.Analysis.PositiveOscillatorQuotient
import CombUnipotent.Analysis.SymplecticSplitTests

/-! # From finite-dimensional Heisenberg actions to all three Cartan charts -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Heisenberg RootDensity

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H] {l : ℕ}
  {s a : Signature} {r : H → Coord s.rank} {t : G → Coord a.rank}
  {X : Defining s r} {Y : Defining a t} {O : Oscillator (H × G) l}

/-- This chart also covers an even orthogonal summand acting with the
linear symplectic factor pulled back to a cover. No equality of the two
root type labels is needed. -/
def DualPair.restrictChart (P : DualPair X Y O) (e : s.kind.mult = a.kind.mult) :
    OscillatorChart (CompactFrame.K l) l O.second.coeff s.kind.mult a.dim s.dim t
      (fun _ ↦ (0 : Coord 0)) := by
  have h : s.copies = a.copies := by
    have h' : (s.copies : ℝ) = (a.copies : ℝ) := by rw [s.copies_eq,a.copies_eq,e]
    exact_mod_cast h'
  have d := (P.equalFrames h).chart
  rw [weights_dim s,h,weights_dim a,a.copies_eq,← e] at d
  refine ⟨d.op,d.cont,d.u,d.v,?_⟩
  intro g y v
  obtain ⟨w,z,k,j,hw,hz,hv⟩ := d.model (1,g) y v
  refine ⟨w,z,k,j,?_,hz,hv⟩
  rw [hw]
  change weightSum s.kind.mult s.dim a.dim (r 1) (t g) = _
  rw [X.data.identity,GrowthStep.weight_zero]

end BMSZ.Analysis.Symplectic

namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open Heisenberg RootDensity MeasureTheory

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {A : ClassicalSpace V} {M : A.MatrixModel H} {a s : Signature} {μ : ℝ}
  (D : Extension G M a)

def defining (D : Extension G M a) : Symplectic.Defining a D.coord :=
  Symplectic.Defining.ofProjection M a D.matched.fits D.cover.proj D.coord fun g ↦
    funext fun i ↦ abs_of_nonneg ((M.coord_ordered a D.matched.fits (D.cover.proj g)).2 i)

variable [IsTopologicalGroup H] [T2Space H]
  [MeasurableSpace H] [BorelSpace H]
  {E U : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  {π : G →* (E →L[ℂ] E)} {J : Pairing E U}
  {α : Type*} {d : RadialPolynomial.Geometry D.coord α}

theorem control (hd : a.kind = s.kind.dual) (hs : a.kind.nu a.dim ≤ s.dim)
    (ho : a.kind.nu a.dim + a.kind.extra - s.dim < μ)
    (h : QuotientDual.Bounded d a.kind.mult μ D.profile π J) :
    ∃ (L : Control a s μ) (p : Seminorm ℂ E) (q : Seminorm ℂ U),
      Continuous p ∧ Continuous q ∧ CoeffBound (Symplectic.coefficients π J) p q (L.U ∘ D.coord) := by
  obtain ⟨W,p,q,_,hw,hp,hq,hb⟩ := h.control D.hc.pos
  exact ⟨⟨hd,hs,ho,W,(isBounded_iff (Data.mult_pos _).le D.hc).mp hw⟩,p,q,hp,hq,hb⟩

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension

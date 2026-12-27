import CombUnipotent.Analysis.IntegralTenStage
import CombUnipotent.Analysis.CompactVacuum
import CombUnipotent.Analysis.SymplecticSplitTests

/-! # The canonical Haar, Cartan and spherical data for the corrected estimates -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
open Symplectic.Two ActualMargins
namespace ClassicalGroup


variable (S : ClassicalGroup)

theorem right : S.dg.IsMulRightInvariant := by
  have := S.native.inv S.dg
  rw [← Measure.inv_eq_self S.dg]
  infer_instance

theorem σfinite : SigmaFinite S.dg := by
  have : LocallyCompactSpace S.G := S.native.localG
  infer_instance

theorem continuous : Continuous S.native.coord :=
  (S.native.native.continuous_coord S.sig S.native.matched.fits).comp S.native.cover.cont

theorem onto : Function.Surjective S.native.defining.data.rep :=
  S.matrix.rep.surjective.comp S.native.cover.onto

/-- The linear groups use the matrix model itself. On a metaplectic
cover specify the genuine compact square root. -/
structure CoverData (S : ClassicalGroup) : Prop where
  linear : S.sig.kind ≠ .M → Function.Injective S.native.cover.proj
  square : S.sig.kind = .M → Nonempty (CompactLine.Metaplectic S.native.defining)

variable {S}

def CoverData.standard (d : CoverData S) : Standard S.native.defining where
  matched := S.native.matched
  onto := S.onto
  faithful := fun h ↦ S.matrix.rep.injective.comp (d.linear h)
  mp := fun h ↦ Classical.choice (d.square h)

variable {A U R : ClassicalGroup} {l m n : ℕ}
  {B : Oscillator (S.G × A.G) l} {C : Oscillator (U.G × S.G) m}
  {O : Oscillator (R.G × S.G) n} {j : A.G →* R.G} {ι : U.G →* R.G}
variable {E V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

theorem pairing (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J) :
    Continuous fun p : E × V ↦ J p.1 p.2 := by
  obtain ⟨f,p,q,_,_,hp,hq,h⟩ := hb
  refine pairing_continuous J hp hq (C := f 1) fun x y ↦ ?_
  have h₀ := h 1 x y
  rw [map_one] at h₀
  exact h₀.trans_eq (by ring)

end ClassicalGroup

end InductionStep

end BMSZ.Analysis.SectionTen

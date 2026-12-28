import CombUnipotent.Theory.SiegelScopeConnected

/-! # Connectedness in the actual metaplectic row -/

noncomputable section

namespace BMSZ.Theory.SiegelScope
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelSeed
open Diagonal.Forms
open Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup}
  {D D' : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  {C : MatrixCoordinates A A₀} {C' : MatrixCoordinates U B₀} {C₀ : MatrixCoordinates R T}
  {s : Kind} {xs : DualPart} {q : Orbit.Signs} {m₀ : A.G →* U.G}
  {F : Family A U R s xs q} {i : Cases s xs}
  {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  (p : NativePlane C C' C₀ F i m₀ Z)

include p in
theorem base (h : R.sig.kind = .M) : ConnectedSpace R.H := by
  obtain ⟨hε,hd⟩ := Diagram.symplectic (Or.inr h)
  have hpc := OpenCell.Compact.Symplectic.matrix_preconnected hd C₀.e T hε
    R.native.defining.data.rep R.onto C₀.action
  refine connectedSpace_iff_clopen.mpr ⟨⟨1⟩,?_⟩
  intro B hb
  by_contra! ne
  obtain ⟨x,hx⟩ := ne.1
  obtain ⟨y,hy⟩ := Set.nonempty_compl.mpr ne.2
  obtain ⟨u,rfl⟩ := R.native.cover.onto x
  obtain ⟨v,rfl⟩ := R.native.cover.onto y
  let f := R.native.cover.proj
  have hcover : Set.range T ⊆ (T '' (f ⁻¹' B)) ∪ (T '' (f ⁻¹' Bᶜ)) := by
    rintro _ ⟨z,rfl⟩
    by_cases hz : f z ∈ B
    · exact Or.inl ⟨z,hz,rfl⟩
    exact Or.inr ⟨z,hz,rfl⟩
  obtain ⟨_,_,⟨w,hw,rfl⟩,z,hz,he⟩ := isPreconnected_closed_iff.mp hpc _ _
    (p.proper.isClosedMap _ (hb.isClosed.preimage R.native.cover.cont))
    (p.proper.isClosedMap _ (hb.isOpen.isClosed_compl.preimage R.native.cover.cont))
    hcover ⟨T u,Set.mem_range_self _,u,hx,rfl⟩ ⟨T v,Set.mem_range_self _,v,hy,rfl⟩
  have he' : f z = f w := R.matrix.rep.injective ((C₀.same _ _).mp he)
  exact hz (show f z ∈ B by rwa [he'])

open SiegelFrobenius
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open StarExact.IntegralTests
open SiegelSeed Diagonal.Forms
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
open SiegelResidual
variable (P : SiegelProblem)
open SiegelLength

theorem metaplectic (h : P.s = .B) : ConnectedSpace P.R.G := by
  have ha := admitted P
  have hm : P.R.sig.kind = .M := by rw [ha.kind,h]; rfl
  have hn : 0 < P.R.sig.p := by rw [ha.split.1,h,SiegelLength.rank]; have := ha.size; omega
  have := base P.factors.chart.frame.native hm
  exact connected ha.cover hm hn

end BMSZ.Theory.SiegelScope

import CombUnipotent.LeviExtension.BaseDeck
import CombUnipotent.LeviExtension.BaseFibre

/-! # The full stabilizer invariants on a classical cover -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular
open MeasureTheory

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}


/-- The coordinate algebra of the orbit, pulled back along the matrix map. -/
def orbitAlgebra (s : Cover G Q) (a : End ℂ V) : Subalgebra ℂ (G → ℂ) :=
  Algebra.adjoin ℂ (Set.range (entry s a))

theorem orbit_invariant (s : Cover G Q) (a : End ℂ V) {f : G → ℂ}
    (hf : f ∈ orbitAlgebra s a) (g h : G) (hh : fixes s a h) : f (g*h) = f g := by
  induction hf using Algebra.adjoin_induction with
  | mem _ hx =>
    obtain ⟨i,rfl⟩ := hx
    have he := (orbit_fibre s a g (g*h)).mpr (by rw [inv_mul_cancel_left]; exact hh)
    exact ((entries_equal s a _ _).mpr he i).symm
  | algebraMap _ => rfl
  | add _ _ _ _ hx hy => exact congrArg₂ (· + ·) hx hy
  | mul _ _ _ _ hx hy => exact congrArg₂ (· * ·) hx hy

variable [FiniteDimensional ℂ V]

theorem orbit_regular (s : Cover G Q) (a : End ℂ V) {f : G → ℂ}
    (hf : f ∈ orbitAlgebra s a) : MatrixMap s f := by
  induction hf using Algebra.adjoin_induction with
  | mem _ hx =>
    obtain ⟨i,rfl⟩ := hx
    exact entry_matrix s a i
  | algebraMap c => exact MatrixMap.constant c
  | add _ _ _ _ hx hy => exact hx.add hy
  | mul _ _ _ _ hx hy => exact hx.smul hy

theorem extend_polynomial [TopologicalSpace s.realCompact]
    (hc : CompactCoordinates s) (a : End ℂ V) {u : C(s.realCompact,ℂ)}
    (hu : u ∈ polynomials (compactEntry hc a)) :
    ∃ p ∈ orbitAlgebra s a, ∀ k : s.realCompact, p k.val = u k := by
  induction hu using Algebra.adjoin_induction with
  | mem _ hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨entry s a i,Algebra.subset_adjoin (Set.mem_range_self i),fun _ ↦ rfl⟩
  | algebraMap c => exact ⟨_,(orbitAlgebra s a).algebraMap_mem c,fun _ ↦ rfl⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨x,hx,ex⟩ := hx
    obtain ⟨y,hy,ey⟩ := hy
    exact ⟨_,(orbitAlgebra s a).add_mem hx hy,fun k ↦ congrArg₂ (· + ·) (ex k) (ey k)⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨x,hx,ex⟩ := hx
    obtain ⟨y,hy,ey⟩ := hy
    exact ⟨_,(orbitAlgebra s a).mul_mem hx hy,fun k ↦ congrArg₂ (· * ·) (ex k) (ey k)⟩

/-- Invariance on the real compact part of the right stabilizer is
enough, including when that stabilizer has several components. -/
theorem polynomial_of_compact (hs : ClassicalCover s)
    (a : End ℂ V) (ha : ∀ x, Q.J (a x) = a (Q.J x)) {f : G → ℂ}
    (hf : f ∈ CoverRing.ring s)
    (hr : ∀ g h, h ∈ s.realCompact → fixes s a h → f (g*h) = f g) :
    f ∈ orbitAlgebra s a := by
  have hm : MatrixMap s f := by
    apply matrix_of_invariant hs hf
    intro g c e
    have hc : s.rep c ∈ Q.compactGroup := by rw [e]; exact Q.compactGroup.one_mem
    exact hr g c hc (by intro v; rw [e]; rfl)
  obtain ⟨_,_,_,_,_,hc⟩ := hs.topology
  let u : C(s.realCompact,ℂ) := ⟨_,on_compact hc hm⟩
  have hp := compact_recovery hc a ha u (matrix_finite hm u (fun _ ↦ rfl))
    (fun k l h ↦ hr k.val l.val l.prop h)
  obtain ⟨p,he,hp⟩ := extend_polynomial hc a hp
  rw [matrix_dense hs hm (orbit_regular s a he) (fun k ↦ (hp k).symm)]
  exact he

/-- For every real endomorphism, regular functions invariant under
its entire right stabilizer are precisely the orbit polynomials. -/
theorem stabilizer_invariants (hs : ClassicalCover s)
    (a : End ℂ V) (ha : ∀ x, Q.J (a x) = a (Q.J x)) (f : G → ℂ) :
    f ∈ orbitAlgebra s a ↔
      f ∈ CoverRing.ring s ∧ ∀ g h, fixes s a h → f (g*h) = f g := by
  refine ⟨fun hf ↦ ⟨matrix_regular (orbit_regular s a hf),orbit_invariant s a hf⟩,?_⟩
  rintro ⟨hf,hr⟩
  exact polynomial_of_compact hs a ha hf fun g h _ ↦ hr g h

end BMSZ.Theory.LeviExtension.CompactBase

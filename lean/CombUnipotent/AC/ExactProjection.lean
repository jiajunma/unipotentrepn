import CombUnipotent.AC.TargetSymbols
import CombUnipotent.AC.HCSubmodule

/-! # The kernel and the image of a projection before choosing filtrations -/

noncomputable section
namespace BMSZ.AC
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open Homogeneous hiding Poly
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] {M : HC s X} {N : HC s Y} {R : HC s Z}
  [FiniteDimensional ℂ V] {xs : DualPart}


namespace HC

/-- A surjective morphism for the given pair, without filtration data. -/
structure Projection (M : HC s X) (N : HC s Y) where
  p : X →ₗ[ℂ] Y
  respects : Respects M N p
  onto : Function.Surjective p

namespace Projection

variable (p : Projection M N)

def seq : Sequence (sub p.respects.ker) M N where
  j := p.p.ker.subtype
  p := p.p
  left := inclusion p.respects.ker
  right := p.respects
  inj := Subtype.val_injective
  onto := p.onto
  exact := Submodule.range_subtype _

theorem length (hl : M.FiniteLength) : (sub p.respects.ker).FiniteLength ∧ N.FiniteLength :=
  p.seq.length hl

def kernel (F : Filtration M) : Filtration (sub p.respects.ker) :=
  ⟨p.seq.pull F.agrees,p.seq.good_pull F.good F.agrees,fun _ ↦ rfl⟩

def image (F : Filtration M) : Filtration N :=
  ⟨p.seq.push F.agrees,p.seq.good_push F.good F.agrees,fun _ ↦ rfl⟩

theorem kernel_level (F : Filtration M) (n : ℕ) :
    (p.kernel F).levels.space n = (F.levels.space n).comap p.p.ker.subtype := rfl

theorem image_level (F : Filtration M) (n : ℕ) :
    (p.image F).levels.space n = (F.levels.space n).map p.p := rfl

theorem induced (hs : ClassicalCover s) (hx : (shape Q xs).Nonempty)
    (F : Filtration M) (h : F.Supported xs) :
    (p.kernel F).Supported xs ∧ (p.image F).Supported xs ∧
      F.targetCycle hs xs = (p.image F).targetCycle hs xs + (p.kernel F).targetCycle hs xs := by
  let S := p.seq.symbols F.good F.agrees
  obtain ⟨hu,hv,e⟩ := (Mixed.classes (dualCover s) xs).short S.j S.q S.inj S.onto
    S.exact S.left S.right (F.valid hs h)
  refine ⟨?_,?_,?_⟩
  · unfold Filtration.Supported
    rw [slice_rank hx]
    exact ((Mixed.domain _ _ _).mp hu).2.1
  · unfold Filtration.Supported
    rw [slice_rank hx]
    exact ((Mixed.domain _ _ _).mp hv).2.1
  · rw [add_comm]
    exact (congrArg (Bundles.extend (dual_classical hs) xs) e).trans (map_add _ _ _)

/-- The filtrations on all three terms can now be chosen independently. -/
theorem formula (hs : ClassicalCover s) (hx : (shape Q xs).Nonempty)
    (F : Filtration M) (h : F.Supported xs) (U : Filtration N)
    (K : Filtration (sub p.respects.ker)) :
    K.Supported xs ∧ U.Supported xs ∧
      F.targetCycle hs xs = U.targetCycle hs xs + K.targetCycle hs xs := by
  obtain ⟨hk,hu,e⟩ := p.induced hs hx F h
  obtain ⟨ha,ea⟩ := (p.kernel F).transport hs hx hk K
  obtain ⟨hb,eb⟩ := (p.image F).transport hs hx hu U
  exact ⟨ha,hb,e.trans (congrArg₂ (· + ·) eb ea)⟩

end Projection
end HC

end BMSZ.AC

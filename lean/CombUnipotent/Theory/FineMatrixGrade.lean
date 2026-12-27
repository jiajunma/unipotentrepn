import CombUnipotent.Theory.FineMatrixNative
import CombUnipotent.Analysis.SymplecticSumGraded

/-! # The compact determinant agrees with the positive grade -/

noncomputable section

namespace BMSZ.Theory.FineMatrix
open BMSZ.Orbit
open GLUnitary (standard)
open GoodUnitary (Slots)
open ClassicalSpace (Coord)
open Matrix
open scoped Classical ComplexConjugate

open Analysis.Symplectic Analysis.Symplectic.OrthogonalSum ClassicalSpace
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n : ℕ}
namespace Frame

/-- The compact quotient chooses the positive Cartan grade. -/
def Positive (F : Frame C n) : Prop :=
  ∀ x, F.read (C.L x) = ClassicalSpace.phase C.d • F.read x

theorem orthogonal_positive (n r : ℕ) : (orthogonalFrame n r).Positive := by
  intro x
  change x.1 = ClassicalSpace.phase 1 • x.1
  simp [ClassicalSpace.phase]

theorem symplectic_positive (n : ℕ) : (symplecticFrame n).Positive := by
  intro x
  rw [symplectic_phase]
  have hp : ClassicalSpace.phase (symplectic n).d = Complex.I := by
    change ClassicalSpace.phase (-1) = _
    norm_num [ClassicalSpace.phase]
  rw [hp]

variable {W : Type} [AddCommGroup W] [Module ℂ W] {E : ClassicalSpace W}

theorem transport_positive (e : V ≃ₗ[ℂ] W)
    (hJ : ∀ x, e (C.J x) = E.J (e x)) (hL : ∀ x, e (C.L x) = E.L (e x))
    (hB : ∀ x y, E.B (e x) (e y) = C.B x y) {F : Frame C n} (hd : C.d = E.d)
    (h : F.Positive) : (transport e hJ hL hB F).Positive := by
  intro x
  obtain ⟨x,rfl⟩ := e.surjective x
  change F.read (e.symm (E.L (e x))) = ClassicalSpace.phase E.d • F.read (e.symm (e x))
  rw [← hL,e.symm_apply_apply,e.symm_apply_apply,← hd,h]

variable [FiniteDimensional ℂ V]

theorem classified_positive [FiniteDimensional ℂ W] (F : Frame C n)
    (hs : C.gradingSignature = E.gradingSignature) (hε : C.ε = E.ε) (hd : C.d = E.d)
    (h : F.Positive) : (F.classified hs hε hd).Positive := by
  unfold classified
  exact transport_positive _ _ _ _ hd h

variable (F : Frame C n)

omit [FiniteDimensional ℂ V] in
theorem read_plus (h : F.Positive) (x : V) : F.read (plus C x) = F.read x := by
  rw [plus_apply,map_smul,map_add,C.S_apply,map_smul,h,inv_smul_smul₀ C.phase_ne_zero]
  module

/-- The quotient readout restricts to a linear isomorphism on the
positive eigenspace. -/
def gradeEquiv (h : F.Positive) (hn : C.gradingSignature.1 = n) :
    Module.End.eigenspace C.S 1 ≃ₗ[ℂ] Coord n := by
  let f := F.read.comp (Module.End.eigenspace C.S 1).subtype
  have hf : Function.Surjective f := by
    intro x
    refine ⟨⟨plus C (F.inl x),by rw [Module.End.mem_eigenspace_iff,S_plus,one_smul]⟩,?_⟩
    exact (F.read_plus h (F.inl x)).trans (F.section_ x)
  have hd : Module.finrank ℂ (Module.End.eigenspace C.S 1) = Module.finrank ℂ (Coord n) := by
    simpa [Coord,ClassicalSpace.gradingSignature] using hn
  exact LinearEquiv.ofBijective f
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hf,hf⟩

/-- Agreement with the determinant used to define the metaplectic
phase in the oscillator model. -/
theorem det_rho (D : Model C G) (h : F.Positive) (hn : C.gradingSignature.1 = n)
    (k : D.compact) :
    (D.rho F k).det = LinearMap.det (positive C (D.act k)) := by
  let u := F.gradeEquiv h hn
  let a := grade C (D.act k) k.property
  have he : (D.rho F k).mulVecLin = u.toLinearMap ∘ₗ a ∘ₗ u.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := u.surjective x
    change D.matrix F k *ᵥ u x = u (a (u.symm (u x)))
    rw [u.symm_apply_apply]
    exact (D.read_compact F k x.val).symm
  rw [← Matrix.det_mulVecLin,he,LinearMap.det_conj,det_grade C _ k.property]

end Frame

end BMSZ.Theory.FineMatrix

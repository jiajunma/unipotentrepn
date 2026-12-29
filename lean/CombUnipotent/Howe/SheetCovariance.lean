import CombUnipotent.Howe.SheetVector

/-!
# Testing equivariance of the differential on the real compact group

The adjoint orbit is polynomial in the matrix. Acting on the vector
factor retains the two terms of the sheet decomposition.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen Analysis.SectionTen.Moment
open OrbitFibre OrbitFibre.Regular PolynomialImage
open ClassicalSpace ClassicalSpace.PolarOrbit

variable {V G X Y Z : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] {Q : ClassicalSpace V} {s : Cover G Q}

theorem Rational.vector {p : G → Module.End ℂ X} (h : Rational s p) (x : X) :
    SheetVector s (fun g ↦ p g x) := by
  obtain ⟨a,b,ha,hb,he⟩ := h x
  exact ⟨_,_,⟨a,ha,fun _ ↦ rfl⟩,⟨b,hb,fun _ ↦ rfl⟩,he⟩

theorem SheetVector.pair (B : X →ₗ[ℂ] Y →ₗ[ℂ] Z)
    {f : G → X} {t : G → Y} (hf : MatrixMap s f) (ht : SheetVector s t) :
    SheetVector s (fun g ↦ B (f g) (t g)) := by
  obtain ⟨a,b,ha,hb,he⟩ := ht
  refine ⟨_,_,MatrixMap.pair B hf ha,MatrixMap.pair B hf hb,fun g ↦ ?_⟩
  rw [← map_smul,he,map_add,map_smul]

def compactAd (s : Cover G Q) (g : G) : Q.g →ₗ[ℂ] Q.g :=
  ((s.rep g).conj.toLinearMap.comp Q.g.subtype).codRestrict _
    fun a ↦ Q.conj_mem_g (s.compact g).1 a.prop

variable [FiniteDimensional ℂ V]

theorem compactAd_regular (s : Cover G Q) (a : Q.g) : MatrixMap s (fun g ↦ compactAd s g a) := by
  apply MatrixMap.basis
  intro l
  obtain ⟨L,hL⟩ := l.exists_extend
  let B := LinearMap.mul ℂ (Module.End ℂ V)
  have eq (g : G) : l (compactAd s g a) =
      L (B (B (s.rep g).toLinearMap a.val) (s.rep g⁻¹).toLinearMap) := by
    rw [← hL,map_inv]
    rfl
  simp only [eq]
  exact (MatrixMap.pair B (MatrixMap.pair B (MatrixMap.matrix s) (MatrixMap.constant a.val))
    (MatrixMap.matrix s).inv).post L

theorem Rational.covariance {p : G →* Module.End ℂ X} (hp : Rational s p)
    (hs : Sheet s) (D : Q.g →ₗ[ℂ] Module.End ℂ X)
    (h : ∀ k : s.realCompact, ∀ a x, p k.val (D a x) = D (compactAd s k.val a) (p k.val x))
    (g : G) (a : Q.g) (x : X) : p g (D a x) = D (compactAd s g a) (p g x) :=
  (hp.vector (D a x)).continue_eq (SheetVector.pair D (compactAd_regular s a) (hp.vector x))
    hs (fun k ↦ h k a x) g

end BMSZ.AC

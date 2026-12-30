import CombUnipotent.AC.PairedFull
import CombUnipotent.AC.PairedKernel
import CombUnipotent.Howe.WeylRegular

/-! # The polynomial action of all source isometries on the Weyl algebra -/

noncomputable section

namespace BMSZ.AC.IdealTransfer
open Module Howe ClassicalSpace Analysis.SectionTen.Moment Fock
open ClassicalSpace.PolarOrbit OrbitFibre Howe.CenterImage
open scoped Classical

variable {V W D : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace V} {Q : ClassicalSpace W}
  [Ring D] [Algebra ℂ D] [Nontrivial D] (a : CCR (P.homB Q) D)
  (hd : P.IsHoweDual Q) (full : a.algebra = ⊤)

def post (V : Type) [AddCommGroup V] [Module ℂ V] (g : Q.isometryGroup) :
    End ℂ (V →ₗ[ℂ] W) :=
  (howeAction ((1 : V ≃ₗ[ℂ] V),g.val)).toLinearMap

def rotations (V : Type) [AddCommGroup V] [Module ℂ V] (Q : ClassicalSpace W) :
    Set (End ℂ (V →ₗ[ℂ] W)) :=
  Set.range (post (Q := Q) V)

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem post_mul (g h : Q.isometryGroup) (x : V →ₗ[ℂ] W) :
    post V g (post V h x) = post V (g*h) x := rfl

omit [FiniteDimensional ℂ V] in
theorem compact_le : (Isometry.positive Q).postHowe V ⊆ rotations V Q := by
  rintro _ ⟨k,rfl⟩
  exact ⟨⟨k.val,k.prop.1.1⟩,rfl⟩

omit [FiniteDimensional ℂ W] in
theorem post_form (P : ClassicalSpace V) (g : Q.isometryGroup) (x y : V →ₗ[ℂ] W) :
    P.homB Q (post V g x) (post V g y) = P.homB Q x y :=
  P.homB_howeAction Q (a := 1) (b := g.val) P.isometryGroup.one_mem g.prop x y

def rotate (hd : P.IsHoweDual Q) (full : a.algebra = ⊤) (g : Q.isometryGroup) : D →ₐ[ℂ] D :=
  a.rotate (post V g) (post_form P g) (P.howeSpace Q hd).nondegenerate full

theorem rotate_gen (g : Q.isometryGroup) (x : V →ₗ[ℂ] W) :
    rotate a hd full g (a.gen x) = a.gen (post V g x) :=
  a.rotate_gen _ _ _ _ x

theorem rotate_regular (u : D) :
    MatrixMap (fullCover Q) (fun g ↦ rotate a hd full g u) := by
  have hu : u ∈ Algebra.adjoin ℂ (Set.range a.gen) := full.ge trivial
  induction hu using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨x,rfl⟩ := hu
    simp only [rotate_gen]
    exact ((MatrixMap.matrix (fullCover Q)).post
      ((LinearMap.llcomp ℂ V W W).flip x)).post a.gen
  | algebraMap c =>
    simp only [AlgHom.commutes]
    exact MatrixMap.constant _
  | add u v _ _ hu hv =>
    simp only [map_add]
    exact hu.add hv
  | mul u v _ _ hu hv =>
    simp only [map_mul]
    exact MatrixMap.pair (LinearMap.mul ℂ D) hu hv

end BMSZ.AC.IdealTransfer

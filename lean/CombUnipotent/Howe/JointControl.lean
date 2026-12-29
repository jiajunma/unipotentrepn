import CombUnipotent.Howe.JointDense
import CombUnipotent.Howe.JointUniform
import CombUnipotent.Howe.JointQuotient
import CombUnipotent.Howe.QuotientProjective

/-!
# Projective control for the tensor representing an invariant bilinear map

Use one nonzero target coefficient as the open Schwartz quotient.
The uniform scalar estimate on the oscillator controls the dual ball
of the associated quotient operator. The bound is independent of the
chosen finite expansion and of the source compact type.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory Theory.GoodCoinvariant Theory.InducedUnitary Symplectic
open QuotientDual StarExact.Decay BMSZ.Howe
open scoped NNReal SchwartzMap

attribute [local instance] Two.model_poly

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {X U : Action A.G} {Y : Action S.G} {J : Pairing X.V U.V}
  (a : Contragredient P.source (operators X) (operators U) J)
  (b : P.howePair.Joint U Y) (hy : CasselmanWallach P.target (operators Y))

theorem scalar_sum (w : Model P.dim) {n : ℕ} (y : Fin n → Y.V) (x : Fin n → X.V)
    (he : ∀ u, b.B u w = ∑ i, J (x i) u • y i) (M : Y.V →L[ℂ] ℂ) :
    scalarMap a b hy M w = ∑ i, M (y i) • x i := by
  apply (OpenCell.Compact.flip_paired a.pairing).ext
  intro u
  refine (scalar_apply a b hy M w u).trans ?_
  rw [he]
  simp only [LinearMap.flip_apply,map_sum,map_smul,
    smul_eq_mul,mul_comm]

theorem joint_control (q : Model P.dim →L[ℂ] Y.V)
    (hq : Function.Surjective q) (ho : IsOpenMap q)
    (s : Seminorm ℂ (CompletedTensor Y.V X.V)) (hs : Continuous s) :
    ∃ r : Seminorm ℂ (Model P.dim), Continuous r ∧
      ∀ w ∈ finiteSpace A.native.K.subtype P.sourceOperators, ∀ z,
        (∀ u, dualSlice (P := P) a hy u z = b.B u w) → s z ≤ r w := by
  have := a.left.poly
  let : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  let e := (Heisenberg.Fourier.lift P.dim).symm
  obtain ⟨p,Q,C,hp,hC,h⟩ := Heisenberg.Kernel.quotient_projective
    (q.comp e.toContinuousLinearMap) (hq.comp e.surjective) (ho.comp e.isOpenMap) s hs
  obtain ⟨r,hr,hu⟩ := scalar_uniform a b hy Q p hp
  let c : ℝ≥0 := ⟨C,hC⟩
  let t : Seminorm ℂ (Model P.dim) := r
  refine ⟨c • t,continuous_const.mul hr,fun w hw z hz ↦ ?_⟩
  obtain ⟨n,y,x,rfl,he⟩ := joint_finite_tensor a b hy w hw z hz
  refine (h n y x (r w) ?_).trans_eq (mul_comm _ C)
  intro L hL
  have hm := scalar_sum a b hy w y x he (L.comp Q)
  exact (congrArg p hm.symm).le.trans (hu L hL w)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

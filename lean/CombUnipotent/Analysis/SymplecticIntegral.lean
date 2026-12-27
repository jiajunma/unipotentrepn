import CombUnipotent.Analysis.SymplecticCoordinates
import CombUnipotent.Analysis.StandardControlLift
import CombUnipotent.Analysis.ActualMargins

/-!
# Proposition 6.12 in the oscillator representation

The matrix entries on the source can use a nonradial, nonmeasurable
majorant in the sense of Definition 6.5. Only the Haar integration
formula on the source and the indicated spherical estimates are needed.
-/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory ClassicalSpace Heisenberg RootDensity

variable {l : ℕ}
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {hd : C.IsHoweDual D}
  {G H K : Type*} [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K] [CompactSpace K]
  {S T : Signature} {t : G → Analysis.Coord S.rank} {r : H → Analysis.Coord T.rank}

variable {F : Adapted (C.howeSpace D hd) l}
  (X : Coordinates C S t) (Y : Coordinates D T r) (A : Oscillator (G × H) l)
  (e : T.kind = S.kind.dual) (hA : Implements F X.rep Y.rep A) (P : Cover F K)

def restrictedChart (e : T.kind = S.kind.dual) (hA : Implements F X.rep Y.rep A) (P : Cover F K) :
    OscillatorChart K l (fun x ↦ A.coeff (x,1)) S.kind.mult S.dim T.dim t
      (fun _ ↦ (0 : Analysis.Coord 0)) where
  op := (chart X Y A e hA P).op
  cont := (chart X Y A e hA P).cont
  u := (chart X Y A e hA P).u
  v := (chart X Y A e hA P).v
  model g u v := by
    obtain ⟨w,z,k,j,hw,hz,h⟩ := (chart X Y A e hA P).model (g,1) u v
    refine ⟨w,z,k,j,?_,hz,h⟩
    have h₀ := weightSum_joint S.kind.mult S.dim T.dim (t g) (0 : Analysis.Coord 0)
    have h₁ := weightSum_joint S.kind.mult S.dim T.dim (t g) (0 : Analysis.Coord T.rank)
    simp only [Function.comp_apply,Y.identity] at hw
    rw [hw]
    suffices he : -weightSum S.kind.mult S.dim T.dim (t g) (0 : Analysis.Coord T.rank) / 2 =
        -weightSum S.kind.mult S.dim T.dim (t g) (0 : Analysis.Coord 0) / 2 from
      neg_injective ((div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0)).mp he)
    rw [h₀,h₁]
    simp [Analysis.joint,mass,mixed,abs_nonneg]

variable [MeasurableSpace H] [OpensMeasurableSpace H]
    {E U : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
    {dh : Measure H} {J Ξ' : Analysis.Coord T.rank → ℝ} {Ξ : Analysis.Coord S.rank → ℝ}
    {μ : ℝ} {B : H → Pairing E U}

def corrected (S T : Signature) (μ : ℝ) :=
  (T.dim : ℝ) - S.kind.nu S.dim - loss S.kind.delta (ActualMargins.first S T μ)

omit [FiniteDimensional ℂ W] in
include P e hA in
theorem proposition_6_12
    (M : Cartan dh J) (hr : M.coord = r)
    (hs : HC S.kind.alpha S.kind.beta (S.kind.nu S.dim) Ξ)
    (ht : HC T.kind.alpha T.kind.beta (T.kind.nu T.dim) Ξ')
    (hJ : Density T.kind.alpha T.kind.beta (T.kind.nu T.dim) J)
    (hm : 0 < ActualMargins.first S T μ)
    {σ : Type*} {d : RadialPolynomial.Geometry M.coord σ} {f : H → ℝ}
    (hf : RadialPolynomial.BoundedOn d T.kind.mult μ Ξ' f) (Q : Controlled B f) :
    ∃ (p : Seminorm ℂ (CompletedTensor E (Model l))) (q : Seminorm ℂ (CompletedTensor U (Model l)))
      (b : ℝ) (I : MatrixIntegral dh B (fun y ↦ A.coeff (1,y)) p q b),
      0 < b ∧ Nonempty (ReducedBound I.form
        (fun x ↦ CompletedTensor.map (ContinuousLinearMap.id ℂ E) (A.move.left x)) t
        S.kind.mult (corrected S T μ) Ξ) := by
  have he : T.kind.mult = S.kind.mult := by rw [e,Kind.dual_mult]
  unfold Kind.alpha Kind.beta at ht hJ
  rw [he] at ht hJ hf
  have hp : 0 < S.kind.mult := by
    have h := S.kind.alpha_pos
    unfold Kind.alpha at h
    linarith
  have hW := chart X Y A e hA P
  rw [← hr] at hW
  refine OscillatorChart.first_lift_paper hp ht hJ hs M ?_ hf Q A.move hW X.identity ?_
  · unfold ActualMargins.first at hm
    linarith
  · exact fun u v ↦ ((A.coeff_continuous u v).comp
      (continuous_const.prodMk continuous_id)).measurable

end BMSZ.Analysis.Symplectic

import CombUnipotent.Analysis.NativeDenseTensor
import CombUnipotent.Analysis.PositiveCompletion

/-! # Identifying the original radical by testing both dense images -/

noncomputable section
namespace BMSZ.Analysis.Positive.Matching

variable {X Y W H : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {B : Pairing X Y} {i : W → X} {j : W → Y} {L : X →L[ℂ] H}

theorem identify_kernel (hc : Continuous fun z : X × Y ↦ B z.1 z.2)
    (hi : DenseRange i) (hj : DenseRange j)
    (he : ∀ u v, inner ℂ (L (i u)) (L (i v)) = B (i v) (j u)) (x : X) :
    x ∈ B.ker ↔ L x = 0 := by
  have test (u : W) : inner ℂ (L (i u)) (L x) = B x (j u) :=
    hi.induction_on (p := fun z ↦ inner ℂ (L (i u)) (L z) = B z (j u)) x
      (isClosed_eq (continuous_const.inner (𝕜 := ℂ) L.continuous)
        (hc.comp (continuous_id.prodMk continuous_const))) (he u)
  rw [LinearMap.mem_ker]
  constructor
  · intro hx
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    refine hi.induction_on (p := fun z ↦ inner ℂ (L z) (L x) = 0) x
      (isClosed_eq (L.continuous.inner (𝕜 := ℂ) continuous_const) continuous_const)
      (fun u ↦ ?_)
    rw [test,hx]
    rfl
  intro hx
  apply LinearMap.ext
  intro y
  refine hj.induction_on (p := fun z ↦ B x z = 0) y
    (isClosed_eq (hc.comp (continuous_const.prodMk continuous_id)) continuous_const)
    (fun u ↦ ?_)
  rw [← test,hx,inner_zero_right]


/-- Quotient by the kernel of the original bilinear pairing. Invariance
can be checked on the common domain as well. -/
theorem unitary_of_dense {G : Type} (hc : Continuous fun z : X × Y ↦ B z.1 z.2)
    (hi : DenseRange i) (hj : DenseRange j)
    (he : ∀ u v, inner ℂ (L (i u)) (L (i v)) = B (i v) (j u))
    (act : G → X →L[ℂ] X) (actQ : G → (X ⧸ B.ker) → (X ⧸ B.ker))
    (hq : ∀ g x, actQ g (B.ker.mkQ x) = B.ker.mkQ (act g x))
    (hv : ∀ g u v, inner ℂ (L (act g (i u))) (L (act g (i v))) =
      inner ℂ (L (i u)) (L (i v))) :
    ∃ F, UnitaryForm actQ F ∧ ∀ u v, F (B.ker.mkQ (i u)) (B.ker.mkQ (i v)) =
      B (i v) (j u) := by
  have hker := identify_kernel hc hi hj he
  let D := B.ker.liftQ L.toLinearMap (fun x hx ↦ (hker x).mp hx)
  have hd : Continuous D := B.ker.isQuotientMap_mkQ.continuous_iff.mpr L.continuous
  let F : Form (X ⧸ B.ker) := ((innerₛₗ ℂ).comp D).compl₂ D
  have hf (x y) : F (B.ker.mkQ x) (B.ker.mkQ y) = inner ℂ (L x) (L y) := rfl
  refine ⟨F,⟨(hd.comp continuous_fst).inner (𝕜 := ℂ) (hd.comp continuous_snd),
    fun x y ↦ inner_conj_symm (D x) (D y), ?_, ?_⟩, fun u v ↦ (hf _ _).trans (he u v)⟩
  · intro z hz
    obtain ⟨x,rfl⟩ := B.ker.mkQ_surjective z
    have hx : L x ≠ 0 := fun h ↦ hz ((Submodule.Quotient.mk_eq_zero _).mpr ((hker x).mpr h))
    rw [hf]
    exact (sq_pos_of_pos (norm_pos_iff.mpr hx)).trans_eq (inner_self_eq_norm_sq (𝕜 := ℂ) (L x)).symm
  intro g z w
  obtain ⟨x,rfl⟩ := B.ker.mkQ_surjective z
  obtain ⟨y,rfl⟩ := B.ker.mkQ_surjective w
  rw [hq,hq,hf,hf]
  have ha := L.continuous.comp (act g).continuous
  exact hi.induction_on₂ (p := fun a b ↦
    inner ℂ (L (act g a)) (L (act g b)) = inner ℂ (L a) (L b))
    (isClosed_eq ((ha.comp continuous_fst).inner (𝕜 := ℂ) (ha.comp continuous_snd))
      ((L.continuous.comp continuous_fst).inner (𝕜 := ℂ) (L.continuous.comp continuous_snd)))
    (hv g) x y

end BMSZ.Analysis.Positive.Matching

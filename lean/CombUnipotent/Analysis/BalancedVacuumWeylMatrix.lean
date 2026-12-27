import CombUnipotent.Analysis.BalancedVacuumWeylTangent

/-! # Compact real phase velocities and the polarization matrix -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Complex (I)
open Module ClassicalSpace Heisenberg
open scoped InnerProductSpace

variable {l : ℕ}

abbrev PhaseMatrix (l : ℕ) := Matrix (Fin l × Bool) (Fin l × Bool) ℂ

/-- The block equations for a real infinitesimal orthogonal
transformation commuting with the quarter turn. -/
structure CompactBlocks (T : PhaseMatrix l) : Prop where
  skew : ∀ i j, T i j = -T j i
  qp : ∀ i j, T (i,true) (j,false) = -T (i,false) (j,true)
  pp : ∀ i j, T (i,false) (j,false) = T (i,true) (j,true)

def firstBlock (T : PhaseMatrix l) : Matrix (Fin l) (Fin l) ℂ :=
  fun i j ↦ T (i,true) (j,true) - I * T (i,true) (j,false)

namespace Adapted

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {hd : C.IsHoweDual D}
  {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {R : C.MatrixModel G} {S : D.MatrixModel H}
  {p : ℝ → G} {q : ℝ → H} {X : C.k} {Y : D.k}
  [FiniteDimensional ℂ V] (F : Adapted (C.howeSpace D hd) l)

def phaseMatrix (X : C.k) (Y : D.k) : PhaseMatrix l :=
  fun i j ↦ F.infinitesimal X Y (unitAxis j) i

theorem compact_entry (hp : R.Curve p X) (hq : S.Curve q Y) (t : ℝ) :
    (pair hd (R.rep (p t)) (S.rep (q t))).val ∈ (C.howeSpace D hd).compactGroup :=
  C.howeAction_mem_compactGroup D hd ((R.mem_compact _).mp (hp.compact t))
    ((S.mem_compact _).mp (hq.compact t))

theorem phase_skew (hp : R.Curve p X) (hq : S.Curve q Y) (i j : Fin l × Bool) :
    F.phaseMatrix X Y i j = -F.phaseMatrix X Y j i := by
  let U := fun t ↦ pair hd (R.rep (p t)) (S.rep (q t))
  have hu (t) : U t * U (-t) = 1 := by
    rw [show U t * U (-t) = pair hd (R.rep (p t) * R.rep (p (-t)))
      (S.rep (q t) * S.rep (q (-t))) from rfl,
      path_inverse hp,path_inverse hq,map_inv,map_inv,mul_inv_cancel,mul_inv_cancel]
    rfl
  have he (t) : F.act (U t) (unitAxis j) i = F.act (U (-t)) (unitAxis i) j := by
    have h₁ := F.inner_preserved (U t) (compact_entry (hd := hd) hp hq t)
      (F.act (U (-t)) (unitAxis i)) (unitAxis j)
    rw [← F.act_mul,hu,F.act_one] at h₁
    simpa [unitAxis,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right] using h₁
  have h₁ : HasDerivAt (fun t ↦ ((F.act (U t) (unitAxis j) i : ℝ) : ℂ))
      (F.phaseMatrix X Y i j) 0 := F.tangent hp hq _ _
  have h₂ : HasDerivAt (fun t ↦ ((F.act (U t) (unitAxis i) j : ℝ) : ℂ))
      (F.phaseMatrix X Y j i) (-(0:ℝ)) := by rw [neg_zero]; exact F.tangent hp hq _ _
  simp_rw [he] at h₁
  simpa using h₁.unique (h₂.scomp (h := fun t ↦ -t) 0 (hasDerivAt_id' (0:ℝ)).neg)

theorem phase_blocks (hp : R.Curve p X) (hq : S.Curve q Y) :
    CompactBlocks (F.phaseMatrix X Y) := by
  let U := fun t ↦ pair hd (R.rep (p t)) (S.rep (q t))
  have he (j : Fin l) (t : ℝ) :
      F.act (U t) (unitAxis (j,false)) = turn l (F.act (U t) (unitAxis (j,true))) := by
    rw [← turn_axis]
    exact F.commutes (U t) (compact_entry (hd := hd) hp hq t) _
  have ht (i j) : HasDerivAt (fun t ↦ ((F.act (U t) (unitAxis j) i : ℝ) : ℂ))
      (F.phaseMatrix X Y i j) 0 := F.tangent hp hq _ _
  refine ⟨F.phase_skew hp hq, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · have hx := ht (i,true) (j,false)
    simp_rw [he,turn_q,Complex.ofReal_neg] at hx
    exact hx.unique (ht (i,false) (j,true)).neg
  · have hx := ht (i,false) (j,false)
    simp_rw [he,turn_p] at hx
    exact hx.unique (ht (i,true) (j,true))

theorem compact_phase (X : C.k) (Y : D.k) :
    Oscillator.compactMatrix hd F.annihilationBasis X Y = firstBlock (F.phaseMatrix X Y) := by
  ext i j
  rw [Oscillator.compactMatrix,LinearMap.toMatrix_apply, F.annihilation_repr]
  change F.e.symm (pathVelocity X Y (F.annihilationBasis j).val) (i,true) = _
  rw [F.annihilation_vector]
  have h (f g : V →ₗ[ℂ] W) :
      pathVelocity X Y (f - I • g) = pathVelocity X Y f - I • pathVelocity X Y g := by
    ext x
    simp [pathVelocity]
    module
  rw [h,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rfl

end Adapted
end BMSZ.Analysis.Symplectic

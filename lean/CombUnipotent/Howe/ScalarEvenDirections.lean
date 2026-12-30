import CombUnipotent.Theory.SiegelRotationFibers
import CombUnipotent.Theory.SiegelCharacterKernel
import CombUnipotent.Howe.ReciprocalSource
import CombUnipotent.Theory.SiegelBarrierFirst

/-! # Derivatives and the compact integral on the ordinary graph -/

namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar.Orthogonal
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Family
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD
open BMSZ.Analysis.OpenCell BMSZ.Analysis.OpenCell.Compact BMSZ.Analysis.OpenCell.Compact.Diagonal.Forms
open scoped Classical

open BMSZ.Analysis.QuotientDual BMSZ.Analysis.StarExact MeasureTheory
open BMSZ.Analysis.Symplectic BMSZ.Analysis.Symplectic.Two
open BMSZ.Theory.GoodIntegral BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis
open BMSZ.Theory.SiegelGenerator
open scoped Matrix ComplexConjugate
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv

/-- Differentiate the determinant factor at any real exponent. -/
theorem real_jacobian {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}
    {Q : Form ι b} {X Y : Matrix ι ι ℂ} {M : ℝ → Matrix ι ι ℂ}
    (hx : Q.sharp X = Xᴴ) (hy : Q.sharp Y = Yᴴ)
    (h₀ : M 0 = 1)
    (hd : ∀ i j, HasDerivAt (fun t ↦ M t i j) ((-(Q.sharp Y * X)) i j) 0)
    (r : ℝ) :
  HasDerivAt (fun t ↦ ((‖(M t).det‖⁻¹ ^ r : ℝ) : ℂ))
        ((r:ℂ) * Q.coordinate X Y) 0 := by
  have he := Fock.jacobi_one h₀ hd
  have ht : (M 0).det = 1 := by rw [h₀, Matrix.det_one]
  rw [Matrix.trace_neg, Matrix.trace_mul_comm, Q.adjoint] at he
  have hm := SiegelGraph.real_norm he ht
  have hv := ((hm.inv (by simp [ht])).rpow_const (p := r) (Or.inl (by simp [ht]))).ofReal_comp
  have hh := Complex.conj_eq_iff_re.mp (SiegelGraph.coordinate_real hx hy)
  simp only [Form.coordinate] at hh ⊢
  simpa only [Pi.inv_apply, ht, norm_one, inv_one, Real.one_rpow, mul_one,
    Complex.neg_re, neg_neg, one_pow, div_one, Complex.ofReal_mul,
    Complex.ofReal_one, one_mul, hh, mul_comm] using hv

/-- An elementary matrix extracts one coordinate and is a real direction. -/
theorem single_coordinate {ι : Type} [Fintype ι] [DecidableEq ι]
    {Q : Form ι false} (ht : ∀ X, Q.sharp X = Xᵀ) (X : Matrix ι ι ℂ) (i j : ι) :
  Q.coordinate X (Matrix.single i j 1) = X i j ∧
        Q.sharp (Matrix.single i j 1) = (Matrix.single i j 1)ᴴ := by
  constructor
  · rw [Form.coordinate, ht, Matrix.trace_mul_comm, Matrix.trace_single_mul, one_smul,
      Matrix.transpose_apply]
  · rw [ht]
    ext a b
    simp [Matrix.single]

/-- The quadratic and constant terms of the elementary graph derivative. -/
theorem single_motion {ι : Type} [Fintype ι] [DecidableEq ι]
    {Q : Form ι false} (ht : ∀ X, Q.sharp X = Xᵀ) (X : Matrix ι ι ℂ)
    (h : Q.sharp X * X = 1) (i j a b : ι) :
    (X * (Q.sharp (Matrix.single i j (1:ℂ)) * X -
      Q.sharp X * Matrix.single i j (1:ℂ))) a b =
      X a j * X i b - Matrix.single i j (1:ℂ) a b := by
  rw [mul_sub, ← mul_assoc X (Q.sharp X), mul_eq_one_comm.mp h, one_mul,
    ht, Matrix.transpose_single, Matrix.sub_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [Matrix.single_mul_apply_same, one_mul]
  intro k _ hk
  rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hk, mul_zero]

/-- The real squared distance detects equality of the two matrices. -/
theorem fibre_point {ι : Type} [Fintype ι] {X Y : Matrix ι ι ℂ}
    (h : (∑ p : ι × ι, (X p.1 p.2 - Y p.1 p.2) *
      conj (X p.1 p.2 - Y p.1 p.2)) = 0) :
  X = Y := by
  have ht := congrArg Complex.re h
  simp only [Complex.re_sum, Complex.mul_conj, Complex.ofReal_re, Complex.zero_re] at ht
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun (p : ι × ι) _ ↦ Complex.normSq_nonneg (X p.1 p.2 - Y p.1 p.2))).mp ht
  exact Matrix.ext fun i j ↦ sub_eq_zero.mp
    (Complex.normSq_eq_zero.mp (hz (i, j) (Finset.mem_univ _)))

/-- For the trivial character the bilinear compact integral pairs two copies of the given space. -/
theorem self_source {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
    {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
    {L : Sections R} (S : ScalarSection u 1 L) :
  CompactSource R.dk R.native.K.subtype L.τ L.τ
        ((scalar_pair S.compact S.compact).form R.dk) := by
  have hc : Continuous (1 : u.frame.native.large →* ℂ) := continuous_const
  have h := S.full.opposite S.full Extension.conjugate_set
    (Directional.compact_reciprocal (u := u) (ψ := (1 : u.frame.native.large →* ℂ)) hc)
  refine scalar_source (dk := R.dk) (i := R.native.K.subtype)
    (B := (scalar_pair S.compact S.compact).form R.dk) (l := S.compact) (r := S.compact)
    (π := L.τ) (σ := L.τ) (fun _ _ ↦ rfl) S.inj S.inj h h ?_ ?_ ?_ ?_ ?_
  · exact SiegelCharacter.adjoint S S hc
  · exact fun k x ↦ S.translate x k
  · exact fun x ↦ (CW.Images.scalar_strong S hc x).comp continuous_subtypeVal
  · exact fun x ↦ (CW.Images.scalar_strong S hc x).comp continuous_subtypeVal
  · intro x
    rw [map_one, map_one]
    rfl

/-- A closed invariant subspace contains the compact average of every one of its vectors. -/
theorem mean_section {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
    {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
    {L : Sections R} (S : ScalarSection u 1 L)
    {M : Submodule ℂ L.X} (hM : SiegelResidual.Subrepresentation L.τ M)
    {x : L.X} (hx : x ∈ M) :
  ∃ y ∈ M, ∀ a, S.compact y a = SiegelCharacter.average S x := by
  have h : Continuous (1 : u.frame.native.large →* ℂ) := continuous_const
  obtain ⟨y, hy, hr⟩ := SiegelCharacter.average_represents S
    (fun v ↦ (CW.Images.scalar_strong S h v).comp continuous_subtypeVal) x
  refine ⟨y, ?_, hy⟩
  haveI := Moment.separating_quotient hM.1
  apply (Submodule.Quotient.mk_eq_zero M).mp
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro f
  let g := f.comp M.mkQL
  have hz (a : R.native.K) : g (L.τ (R.native.K.subtype a) x) = 0 :=
    (congrArg f ((Submodule.Quotient.mk_eq_zero M).mpr (hM.2 _ _ hx))).trans (map_zero f)
  change g y = f 0
  rw [(hr g).2, map_zero]
  simp only [hz, integral_zero]

/-- A representation with only the two endpoint subspaces has strict chains of length at most one. -/
theorem two_subspaces {G X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (π : G → X →L[ℂ] X)
    (h : ∀ V, SiegelResidual.Subrepresentation π V → V = ⊥ ∨ V = ⊤) :
  SiegelResidual.AtMost π 1 := by
  have aux {V n} (c : SiegelResidual.Chain π ⊥ V n) :
      n = 0 ∨ (n = 1 ∧ V = ⊤) := by
    induction c with
    | start => exact Or.inl rfl
    | step c lt hv ih =>
      rcases ih with rfl | ⟨_, eq⟩
      · exact Or.inr ⟨rfl, (h _ hv).resolve_left
          (fun e ↦ lt.not_ge (by rw [e]; exact bot_le))⟩
      · rw [eq] at lt
        exact (lt.not_ge le_top).elim
  intro n c
  rcases aux c with rfl | ⟨rfl, _⟩ <;> decide

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar.Orthogonal

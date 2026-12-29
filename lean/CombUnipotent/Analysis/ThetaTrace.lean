import CombUnipotent.Analysis.ThetaMomentBound

/-!
# Comparing the two compact spectra

Two conjugate tensor Casimirs have the same uniform spectral bound.
Their noncompact terms cancel. Take the trace on a finite-dimensional
piece of an eigenspace for the diagonal compact Laplacian.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.HarishChandra
open Module LinearMap

variable {X : Type} [AddCommGroup X] [Module ℂ X]

theorem four_traces [FiniteDimensional ℂ X] [Nontrivial X]
    (A B T U : Module.End ℂ X) (z : ℂ) (r c : ℝ)
    (hA : ∀ t : ℂ, A.HasEigenvalue t → 0 ≤ t.re)
    (hB : ∀ t : ℂ, B.HasEigenvalue t → r ≤ t.re)
    (hT : ∀ t : ℂ, T.HasEigenvalue t → -c ≤ t.re)
    (hU : ∀ t : ℂ, U.HasEigenvalue t → -c ≤ t.re)
    (he : A + B + T + U = z • LinearMap.id) :
    r - 2*c ≤ z.re := by
  have e := congrArg (fun f ↦ (trace ℂ X f).re) he
  simp only [map_add, Complex.add_re, map_smul, smul_eq_mul, trace_id,
    Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at e
  have hn : (0:ℝ) < finrank ℂ X := by exact_mod_cast Module.finrank_pos
  apply (mul_le_mul_iff_right₀ hn).mp
  linarith [trace_nonneg hA, trace_lower r hB, trace_lower (-c) hT, trace_lower (-c) hU]

/-- The span of the relevant endomorphism orbits is finite on a
compact finite vector. It suffices to assume this for the given family. -/
def LocallyFinite (A B T U : Module.End ℂ X) : Prop :=
  ∀ x, ∃ R : Submodule ℂ X, FiniteDimensional ℂ R ∧ x ∈ R ∧
    (∀ y ∈ R, A y ∈ R) ∧ (∀ y ∈ R, B y ∈ R) ∧
    (∀ y ∈ R, T y ∈ R) ∧ (∀ y ∈ R, U y ∈ R)

theorem restrict_value {R : Submodule ℂ X} {L : Module.End ℂ X}
    {h : ∀ x ∈ R, L x ∈ R} {z : ℂ} (hz : Module.End.HasEigenvalue (L.restrict h) z) :
    L.HasEigenvalue z := by
  obtain ⟨x,hx,hn⟩ := hz.exists_hasEigenvector
  exact Module.End.hasEigenvalue_of_hasEigenvector (x := x.val)
    ⟨Module.End.mem_eigenspace_iff.mpr
      (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hx)),fun e ↦ hn (Subtype.ext e)⟩

theorem trace_in_eigenspace {A B T U L : Module.End ℂ X} {z : ℂ} {r c : ℝ}
    (hA : ∀ t : ℂ, A.HasEigenvalue t → 0 ≤ t.re)
    (hB : ∀ t : ℂ, B.HasEigenvalue t → r ≤ t.re)
    (hT : ∀ t : ℂ, T.HasEigenvalue t → -c ≤ t.re)
    (hU : ∀ t : ℂ, U.HasEigenvalue t → -c ≤ t.re)
    (lf : LocallyFinite A B T U)
    (ca : Commute L A) (cb : Commute L B) (ct : Commute L T) (cu : Commute L U)
    (he : A + B + T + U = L) (hz : L.HasEigenvalue z) :
    r - 2*c ≤ z.re := by
  obtain ⟨x,hx,hn⟩ := hz.exists_hasEigenvector
  obtain ⟨R,hr,hm,ra,rb,rt,ru⟩ := lf x
  let S := R ⊓ L.eigenspace z
  have : FiniteDimensional ℂ S := Submodule.finiteDimensional_of_le
    (show S ≤ R from inf_le_left)
  have : Nontrivial S := ⟨⟨⟨x,hm,hx⟩,0,fun e ↦ hn (congrArg Subtype.val e)⟩⟩
  have stable {D : Module.End ℂ X} (hd : ∀ y ∈ R, D y ∈ R) (hc : Commute L D) :
      ∀ y ∈ S, D y ∈ S := by
    intro y hy
    refine ⟨hd _ hy.1,Module.End.mem_eigenspace_iff.mpr ?_⟩
    rw [show L (D y) = D (L y) from DFunLike.congr_fun hc.eq y,
      Module.End.mem_eigenspace_iff.mp hy.2,map_smul]
  refine four_traces (A.restrict (stable ra ca)) (B.restrict (stable rb cb))
    (T.restrict (stable rt ct)) (U.restrict (stable ru cu)) z r c
    (fun _ h ↦ hA _ (restrict_value h)) (fun _ h ↦ hB _ (restrict_value h))
    (fun _ h ↦ hT _ (restrict_value h)) (fun _ h ↦ hU _ (restrict_value h)) ?_
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  change (A+B+T+U) y.val = z • y.val
  rw [he]
  exact Module.End.mem_eigenspace_iff.mp y.prop.2

end BMSZ.Analysis.SectionTen.HarishChandra

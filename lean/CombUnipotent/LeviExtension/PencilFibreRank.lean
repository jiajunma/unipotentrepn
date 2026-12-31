import CombUnipotent.LeviExtension.PencilFibreImage
import CombUnipotent.LeviExtension.PencilFibreKernel

/-! # The linear equivalence transports the pencil fibre kernels and their finranks -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {W : Type} [AddCommGroup W] [Module ℂ W]
    (D N : End ℂ V) (S y : End ℂ W) (r : V ≃ₗ[ℂ] W)
    (n : ℕ) (a : ℂ)

/-- The linear equivalence transports the pencil fibre kernels and their finranks. -/
theorem pencil_fibre_rank (hs : ∀ x, S (r x) = r (D x)) (hy : ∀ x, y (r x) = r (N x)) :
    finrank ℂ (pencilFibreKernel S y n a) = finrank ℂ (pencilFibreKernel D N n a) := by
  have H : ∀ k : ℕ, ∀ x : V, (y ^ k) (r x) = r ((N ^ k) x) := by
    intro k
    induction k with
    | zero =>
        intro x
        simp
    | succ k ih =>
        intro x
        rw [pow_succ y k, pow_succ N k]
        change (y ^ k) (y (r x)) = r ((N ^ k) (N x))
        rw [hy x, ih (N x)]
  have hmem : ∀ v : V, v ∈ pencilFibreKernel D N n a ↔
      r v ∈ pencilFibreKernel S y n a := by
    intro v
    simp only [pencilFibreKernel, Submodule.mem_inf, LinearMap.mem_ker,
      Module.End.mem_eigenspace_iff, LinearMap.mem_range, and_assoc]
    constructor
    · rintro ⟨hN, hD, hrange⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [hy v, hN, map_zero]
      · rw [hs v, hD, r.map_smul]
      · rcases hrange with ⟨u, hu⟩
        refine ⟨r u, ?_⟩
        rw [H n u, hu]
    · rintro ⟨hY, hS, hrange⟩
      refine ⟨?_, ?_, ?_⟩
      · apply r.injective
        calc
          r (N v) = y (r v) := (hy v).symm
          _ = 0 := hY
          _ = r 0 := (map_zero r).symm
      · apply r.injective
        calc
          r (D v) = S (r v) := (hs v).symm
          _ = a • r v := hS
          _ = r (a • v) := (r.map_smul a v).symm
      · rcases hrange with ⟨z, hz⟩
        rcases r.surjective z with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        apply r.injective
        calc
          r ((N ^ n) u) = (y ^ n) (r u) := (H n u).symm
          _ = (y ^ n) z := by rw [hu]
          _ = r v := hz
  let f : pencilFibreKernel D N n a →ₗ[ℂ] pencilFibreKernel S y n a :=
    { toFun := fun v => ⟨r v.val, (hmem v.val).mp v.property⟩
      map_add' := by
        intro u v
        apply Subtype.ext
        change r (u.val + v.val) = r u.val + r v.val
        exact r.map_add u.val v.val
      map_smul' := by
        intro c v
        apply Subtype.ext
        change r (c • v.val) = c • r v.val
        exact r.map_smul c v.val }
  have hf_inj : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    apply r.injective
    have huv' : (f u).val = (f v).val := congrArg Subtype.val huv
    change r u.val = r v.val at huv'
    exact huv'
  have hf_surj : Function.Surjective f := by
    intro w
    rcases r.surjective w.val with ⟨v, hv⟩
    have hvA : v ∈ pencilFibreKernel D N n a := by
      apply (hmem v).mpr
      rw [hv]
      exact w.property
    refine ⟨⟨v, hvA⟩, ?_⟩
    apply Subtype.ext
    exact hv
  let e := LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
  exact (e.finrank_eq).symm

end BMSZ.Theory.LeviExtension.Effective

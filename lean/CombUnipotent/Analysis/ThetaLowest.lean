import CombUnipotent.Analysis.ThetaTrace

/-!
# A low compact eigenvalue on every nonzero subquotient

The bound depends only on the defining representation and the
spectral bounds of the two tensor Casimirs. The infimum of the
compact eigenvalues does not need to be attained.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.HarishChandra
open Module LinearMap BMSZ.ClassicalSpace
open scoped Classical

variable {I V X Y : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

theorem post_eigenvalue {B : Module.End ℂ X} {z : ℂ}
    (h : Module.End.HasEigenvalue (homEnd (1 : Module.End ℂ V) B) z) :
    B.HasEigenvalue z := by
  obtain ⟨f,hf,hn⟩ := h.exists_hasEigenvector
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! e
    exact hn (LinearMap.ext e)
  exact Module.End.hasEigenvalue_of_hasEigenvector (x := f x)
    ⟨Module.End.mem_eigenspace_iff.mpr (DFunLike.congr_fun
      (Module.End.mem_eigenspace_iff.mp hf) x),hx⟩

theorem diagonal_on_submodule {a : I → Module.End ℂ V}
    {b : I → Module.End ℂ X} {d : I → Module.End ℂ Y} (j : Y →ₗ[ℂ] X)
    (hj : Function.Injective j) (he : ∀ i y, j (d i y) = b i (j y)) {z : ℂ}
    (hz : (laplace (fun i ↦ diagonal (a i) (d i))).HasEigenvalue z) :
    (laplace (fun i ↦ diagonal (a i) (b i))).HasEigenvalue z := by
  obtain ⟨f,hf,hn⟩ := hz.exists_hasEigenvector
  have e (i : I) (g : V →ₗ[ℂ] Y) :
      diagonal (a i) (b i) (j.comp g) = j.comp (diagonal (a i) (d i) g) := by
    ext x
    rw [diagonal_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      diagonal_apply, map_sub,he]
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := j.comp f)
    ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h ↦ hn (LinearMap.ext (fun x ↦
      hj ((DFunLike.congr_fun h x).trans (map_zero j).symm)))⟩
  have h := Module.End.mem_eigenspace_iff.mp hf
  ext x
  have hc := congrArg j (DFunLike.congr_fun h x)
  simp only [laplace_apply,LinearMap.neg_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    map_neg,map_sum,map_smul] at hc
  simp only [laplace_apply,e,LinearMap.neg_apply,LinearMap.sum_apply,LinearMap.comp_apply,
    LinearMap.smul_apply,hc]

def hasPiece (b : I → Module.End ℂ X) (z : ℂ) : Prop :=
  ∃ W : Submodule ℂ X, FiniteDimensional ℂ W ∧ Nontrivial W ∧
    ∃ h : ∀ i, ∀ x ∈ W, b i x ∈ W, laplace (fun i ↦ (b i).restrict (h i)) = z • LinearMap.id

/-- A compact module is allowed to be infinite-dimensional. We only
use finite compact subspaces and the actions of the displayed operators. -/
structure CompactSpectrum (a : I → Module.End ℂ V) (b : I → Module.End ℂ X) : Prop where
  exists_value : ∃ z : ℂ, (laplace b).HasEigenvalue z
  finite_piece : ∀ z, (laplace b).HasEigenvalue z → hasPiece b z
  positive : ∀ z, (laplace b).HasEigenvalue z → 0 ≤ z.re
  positive_tensor : ∀ t : ℝ, ∀ z,
    (laplace (fun i ↦ diagonal (a i) ((t:ℂ) • b i))).HasEigenvalue z → 0 ≤ z.re

/-- Data on the two tensor operators. Both must preserve the compact
diagonal eigenspaces. Their sum recovers twice the compact interaction. -/
structure TensorBounds (a : I → Module.End ℂ V) (b : I → Module.End ℂ X)
    (T U : Module.End ℂ (V →ₗ[ℂ] X)) (c : ℝ) : Prop where
  lower : ∀ t : ℂ, T.HasEigenvalue t → -c ≤ t.re
  other : ∀ t : ℂ, U.HasEigenvalue t → -c ≤ t.re
  cancel : T + U = (2:ℂ) • mixed a b
  fin : LocallyFinite (homEnd (laplace a) 1) (homEnd 1 (laplace b)) T U
  first : Commute (laplace (fun i ↦ diagonal (a i) (b i))) (homEnd (laplace a) 1)
  second : Commute (laplace (fun i ↦ diagonal (a i) (b i))) (homEnd 1 (laplace b))
  left : Commute (laplace (fun i ↦ diagonal (a i) (b i))) T
  right : Commute (laplace (fun i ↦ diagonal (a i) (b i))) U

variable [FiniteDimensional ℂ V] {a : I → Module.End ℂ V} {b : I → Module.End ℂ X}
  {T U : Module.End ℂ (V →ₗ[ℂ] X)} {c : ℝ}

theorem TensorBounds.shift (h : TensorBounds a b T U c)
    (ha : ∀ z, (laplace a).HasEigenvalue z → 0 ≤ z.re)
    {r : ℝ} (hs : ∀ z, (laplace b).HasEigenvalue z → r ≤ z.re)
    {z : ℂ} (hz : (laplace (fun i ↦ diagonal (a i) (b i))).HasEigenvalue z) :
    r - 2*c ≤ z.re := by
  refine trace_in_eigenspace ?_ (fun _ e ↦ hs _ (post_eigenvalue e)) h.lower h.other
    h.fin h.first h.second h.left h.right ?_ hz
  · intro t ht
    obtain ⟨f,hf,hn⟩ := ht.exists_hasEigenvector
    exact ha _ (pre_eigenvalue hn (fun x ↦ DFunLike.congr_fun
      (Module.End.mem_eigenspace_iff.mp hf) x))
  rw [add_assoc, h.cancel]
  ext f x
  rw [laplace_diagonal_one]
  rfl

omit [FiniteDimensional ℂ V] in
theorem near_infimum (h : CompactSpectrum a b) :
    ∃ z, (laplace b).HasEigenvalue z ∧
      ∀ w, (laplace b).HasEigenvalue w → z.re - 1 ≤ w.re := by
  let s : Set ℝ := {r | ∃ z : ℂ, (laplace b).HasEigenvalue z ∧ z.re = r}
  have hs : s.Nonempty := by
    obtain ⟨z,hz⟩ := h.exists_value
    exact ⟨_,z,hz,rfl⟩
  have hb : BddBelow s := by
    refine ⟨0,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact h.positive z hz
  obtain ⟨_,⟨z,hz,rfl⟩,hl⟩ := exists_lt_of_csInf_lt hs
    (show sInf s < sInf s + 1 by linarith)
  exact ⟨z,hz, fun w hw ↦ (by linarith : z.re - 1 ≤ sInf s).trans
    (csInf_le hb ⟨w,hw,rfl⟩)⟩

theorem low_compact_value (a : I → Module.End ℂ V) {m c : ℝ} (hm : 0 < m) (hc : 0 ≤ c)
    (ht : ∀ i, trace ℂ V (a i) = 0)
    (ha : ∀ i j, trace ℂ V (a i * a j) = if i = j then -(m:ℂ) else 0)
    (hk : ∀ i, Commute (laplace a) (a i))
    (hp : ∀ z, (laplace a).HasEigenvalue z → 0 ≤ z.re) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {X : Type} [AddCommGroup X] [Module ℂ X] (b : I → Module.End ℂ X)
      (T U : Module.End ℂ (V →ₗ[ℂ] X)), CompactSpectrum a b → TensorBounds a b T U c →
      ∃ z, (laplace b).HasEigenvalue z ∧ z.re ≤ R := by
  obtain ⟨R,hr,h⟩ := uniform_compact_bound a hm (show 0 ≤ 1+2*c by positivity) ht ha hk
  refine ⟨R,hr,?_⟩
  intro X _ _ b T U e f
  obtain ⟨z,hz,hl⟩ := near_infimum e
  obtain ⟨W,hw,hn,d,hd⟩ := e.finite_piece _ hz
  refine ⟨z,hz,h _ z (e.positive z hz) hd ?_ ?_⟩
  · intro t u hu
    exact e.positive_tensor t u (diagonal_on_submodule W.subtype W.subtype_injective
      (fun _ _ ↦ rfl) hu)
  intro u hu
  have hu' := diagonal_on_submodule (b := b) W.subtype W.subtype_injective
    (fun _ _ ↦ rfl) hu
  exact (by linarith : z.re - (1 + 2*c) ≤ z.re - 1 - 2*c).trans (f.shift hp hl hu')

end BMSZ.Analysis.SectionTen.HarishChandra

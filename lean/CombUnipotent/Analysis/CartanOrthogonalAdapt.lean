import CombUnipotent.Analysis.CartanOrthogonalGram
import CombUnipotent.Analysis.CartanOrthogonalRadial

/-! # Orthonormal restricted root and compact centralizer bases -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie
open ClassicalSpace RootDensity
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V}

variable {R : Signature} {H : Seed C R} {χ : Coord R.rank → ℝ}
  {A : Module.End ℂ V}




open Finset

def weightSpace (H : Seed C R) (i : R.Positive) : Submodule ℝ (Module.End ℂ V) where
  carrier := {X | X ∈ real C ∧ Acts H (fun t ↦ R.rootVal t i) X}
  zero_mem' := ⟨(real C).zero_mem, fun t ↦ by simp⟩
  add_mem' := by
    rintro X Y ⟨hx,h⟩ ⟨hy,g⟩
    exact ⟨(real C).add_mem hx hy,h.add g⟩
  smul_mem' := by
    rintro a X ⟨hx,h⟩
    exact ⟨(real C).smul_mem a hx, by rw [← Complex.coe_smul]; exact h.smul _⟩

variable [FiniteDimensional ℂ V]

theorem Positive.orthogonalize (P : Positive H) :
    ∃ Q : Positive H, ∀ i j, hs C R (Q.e i) (Q.e j) = if i = j then 1 else 0 := by
  have ht (i j) (x) (hx : x ∈ weightSpace H i) (y) (hy : y ∈ weightSpace H j) :
      hs C R y x • y ∈ weightSpace H i := by
    by_cases he : (fun t ↦ R.rootVal t j) = (fun t ↦ R.rootVal t i)
    · have h := hy.2
      rw [he] at h
      exact (weightSpace H i).smul_mem _ ⟨hy.1,h⟩
    rw [hs_weight hy.2 hx.2 he,zero_smul]
    exact (weightSpace H i).zero_mem
  obtain ⟨v,hv,hm,he⟩ := Gram.adapt (hs C R) (weightSpace H) hs_symm
    (fun _ _ hx ↦ hs_pos R hx.1) ht P.e P.indep (fun i ↦ ⟨P.mem i,P.acts i⟩) univ
  exact ⟨⟨v,fun i ↦ (hm i).1,fun i ↦ (hm i).2,hv⟩,
    fun i j ↦ he i (mem_univ _) j (mem_univ _)⟩

theorem center_equiv (H : Seed C R) :
    ∃ e : (Fin (Module.finrank ℝ (central H)) → ℝ) ≃ₗ[ℝ] central H,
      ∀ i j, hs C R (e (Pi.single i 1)).val (e (Pi.single j 1)).val =
        if i = j then 1 else 0 := by
  let m := Module.finrank ℝ (central H)
  let b := Module.finBasis ℝ (central H)
  have h := b.linearIndependent.map' (central H).subtype (central H).ker_subtype
  obtain ⟨v,hv,hm,he⟩ := Gram.adapt (hs C R) (fun _ : Fin m ↦ central H) hs_symm
    (fun _ _ hx ↦ hs_pos R hx.1) (fun _ _ _ _ _ hy ↦ (central H).smul_mem _ hy)
    _ h (fun i ↦ (b i).property) univ
  let w : Fin m → central H := fun i ↦ ⟨v i,hm i⟩
  have hw : LinearIndependent ℝ w := LinearIndependent.of_comp (central H).subtype hv
  let L : (Fin m → ℝ) →ₗ[ℝ] central H := {
    toFun x := ∑ i, x i • w i
    map_add' x y := by simp [add_smul,sum_add_distrib]
    map_smul' a x := by simp [smul_sum,mul_smul] }
  have hl : Function.Injective L := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
    fun x hx ↦ funext (Fintype.linearIndependent_iff.mp hw x hx))
  have hdim : Module.finrank ℝ (Fin m → ℝ) = Module.finrank ℝ (central H) := by
    simp [m]
  let e := LinearEquiv.ofBijective L
    ⟨hl,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hl⟩
  have ee (i : Fin m) : e (Pi.single i 1) = w i := by
    change (∑ j, (Pi.single i (1:ℝ) : Fin m → ℝ) j • w j) = w i
    simp [Pi.single_apply,ite_smul]
  refine ⟨e,fun i j ↦ ?_⟩
  rw [ee,ee]
  exact he i (mem_univ i) j (mem_univ j)

end BMSZ.Analysis.Polar.Lie

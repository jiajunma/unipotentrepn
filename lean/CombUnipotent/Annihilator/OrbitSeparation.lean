import CombUnipotent.Annihilator.MixedMoments
import CombUnipotent.Annihilator.Invariant

/-! # Polynomial tests separate the full finite orbits -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


variable {Q : R.Lattice} {T : Tensors Q}

theorem orbit_test {t : Dual ℂ (B.Weight → ℂ)}
    (h : ∀ l : List B.h, t (word B.weightEval l) = 0) (μ : B.Weight)
    (s : Finset B.Weight) :
    ∃ f, (∀ x ∈ s, f x = if x = μ then 1 else 0) ∧ t f = 0 := by
  let van (f : B.Weight → ℂ) := ∀ l : List B.h, t (word B.weightEval l * f) = 0
  let closed (f : B.Weight → ℂ) := ∀ g, van g → van (f * g)
  have hc (c) : closed (fun _ ↦ c) := by
    intro g hg l
    change t (word B.weightEval l * (c • g)) = 0
    rw [mul_smul_comm,map_smul,hg,smul_zero]
  have ha (f g) (hf : closed f) (hg : closed g) : closed (fun i ↦ f i + g i) := by
    intro u hu l
    change t (word B.weightEval l * ((f + g) * u)) = 0
    rw [add_mul,mul_add,map_add,hf u hu,hg u hu,add_zero]
  have hm (f g) (hf : closed f) (hg : closed g) : closed (fun i ↦ f i * g i) := by
    intro u hu
    change van (f * g * u)
    rw [mul_assoc]
    exact hf _ (hg _ hu)
  have hs (x y : B.Weight) (hne : x ≠ y) : ∃ f, closed f ∧ f x ≠ f y := by
    obtain ⟨H,hH⟩ : ∃ H, x H ≠ y H := by
      by_contra! he
      exact hne (LinearMap.ext he)
    refine ⟨B.weightEval H,?_,hH⟩
    intro g hg l
    rw [← mul_assoc]
    simpa only [word,List.map_append,List.map_singleton,List.prod_append,List.prod_singleton]
      using hg (l++[H])
  obtain ⟨f,hf,_,he⟩ := finite_test closed hc ha hm hs μ s
  have hu : van 1 := fun l ↦ by rw [mul_one,h]
  exact ⟨f,he,by simpa [word] using hf 1 hu []⟩

theorem character_separates (hv : OrbitCharacters T) (μ ν : B.Weight)
    (hc : R.canonical.χ μ = R.canonical.χ ν) :
    ∃ w : R.weyl, w.val μ = ν := by
  have := R.finite_weyl
  letI : Fintype R.weyl := Fintype.ofFinite _
  let s (ξ : B.Weight) := Finset.univ.val.map (fun w : R.weyl ↦ w.val ξ)
  have hs : s μ = s ν := by
    apply multiset_tests
    intro ξ
    obtain ⟨f,hf,hz⟩ := orbit_test (R.all_moments hv hc) ξ ((s μ).toFinset ∪ (s ν).toFinset)
    refine ⟨f,hf,?_⟩
    rw [orbitDiff_apply,sub_eq_zero] at hz
    simpa only [s,Finset.sum,Multiset.map_map,Function.comp_def] using hz
  have hn : ν ∈ s μ := by
    rw [hs]
    exact Multiset.mem_map.mpr ⟨1,Finset.mem_val.mpr (Finset.mem_univ _),rfl⟩
  obtain ⟨w,_,he⟩ := Multiset.mem_map.mp hn
  exact ⟨w,he⟩

theorem centre_of_characters (hv : OrbitCharacters T) : CentreTheorem R :=
  R.centre_of_separation (R.character_separates hv)

end Flag.Roots
end BMSZ.Counting.Continuation.AV

import CombUnipotent.Analysis.IntegralGoodGeneration
import CombUnipotent.Analysis.IntegralGoodTwist

/-! # Point fibres of the successive ideal layers in Section 8.1 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module
open scoped Classical

variable {R : Type*} [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]
  (I : Ideal R)

/-- The actual powers in the definition of the associated cycle. -/
def power (n : ℕ) : Submodule R M := I ^ n • (⊤ : Submodule R M)

@[simp] theorem power_zero : power M I 0 = ⊤ := by simp [power]

theorem power_succ (n : ℕ) : power M I (n+1) = I • power M I n := by
  rw [power,pow_succ',Submodule.mul_smul,power]

theorem power_le (n : ℕ) : power M I (n+1) ≤ power M I n := by
  rw [power_succ]
  exact Submodule.smul_le.mpr fun c _ _ hy ↦ (power M I n).smul_mem c hy

def multiple : Submodule R M := I • (⊤ : Submodule R M)

abbrev Layer (n : ℕ) := power M I n ⧸ multiple (power M I n) I

theorem multiple_mem (n : ℕ) (x : power M I n) :
    x ∈ multiple (power M I n) I ↔ x.val ∈ power M I (n+1) := by
  rw [power_succ]
  have eq : (multiple (power M I n) I).map (power M I n).subtype = I • power M I n := by
    rw [multiple,Submodule.map_smul'',Submodule.map_subtype_top]
  rw [← eq]
  exact ⟨fun h ↦ ⟨x,h,rfl⟩,fun ⟨y,h,e⟩ ↦ (show y = x from Subtype.ext e) ▸ h⟩

theorem layer_killed (n : ℕ) : I ≤ Module.annihilator R (Layer M I n) := by
  intro c hc
  apply Module.mem_annihilator.mpr
  intro z
  obtain ⟨x,rfl⟩ := (multiple (power M I n) I).mkQ_surjective z
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.smul_mem_smul hc (show x ∈ (⊤ : Submodule R (power M I n)) from trivial))

section Point

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (E : Type*) [AddCommGroup E] [Module (Poly V) E]
  (x : Module.End ℂ V)

/-- On a point of the orbit, the fibre of a layer is the quotient of
the power itself by the maximal ideal of the point. -/
abbrev Fibre := E ⧸ multiple E (point x).asIdeal

theorem fibre_zero (S : Submodule (Poly V) E)
    (h : point x ∉ Module.support (Poly V) E) : Subsingleton (Fibre S x) := by
  have he : ∀ y : S, y ∈ multiple S (point x).asIdeal := by
    intro y
    have hn : ¬ (Submodule.span (Poly V) {y.val}).annihilator ≤ (point x).asIdeal :=
      fun hw ↦ h (Module.mem_support_iff_exists_annihilator.mpr ⟨y.val,hw⟩)
    obtain ⟨f,hf,hg⟩ := Set.not_subset.mp hn
    have hf' : f • y = 0 :=
      Subtype.ext ((Submodule.mem_annihilator_span_singleton _ _).mp hf)
    have hx : ev x f ≠ 0 := fun hm ↦ hg (RingHom.mem_ker.mpr hm)
    let g : Poly V := 1 - MvPolynomial.C (ev x f)⁻¹ * f
    have hgm : g ∈ (point x).asIdeal := by
      apply RingHom.mem_ker.mpr
      dsimp [g]
      rw [map_sub,map_one,map_mul]
      simp [ev,show MvPolynomial.eval (fun a : Coordinate V ↦ a x) f ≠ 0 from hx]
    have he : g • y = y := by
      let b : Poly V := MvPolynomial.C (ev x f)⁻¹
      calc
        g • y = (1 : Poly V) • y - (b * f) • y := sub_smul (1 : Poly V) (b*f) y
        _ = y := by rw [one_smul,mul_smul,hf',smul_zero,sub_zero]
    exact he ▸ Submodule.smul_mem_smul hgm (show y ∈ (⊤ : Submodule (Poly V) S) from trivial)
  have hz (z : Fibre S x) : z = 0 := by
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact (Submodule.Quotient.mk_eq_zero _).mpr (he y)
  exact ⟨fun a b ↦ (hz a).trans (hz b).symm⟩

end Point

end BMSZ.Analysis.SectionTen.Moment

import CombUnipotent.Analysis.IntegralLeviTorus

/-! # Restriction of an algebraic character to each multiplicity space -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Graded
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}


open SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

open StringSpace OrthogonalFamily

open scoped Classical
variable {l : ℕ} {A : StringFamily C l} {k : Kind}

namespace Levi
open BMSZ.Analysis.SectionTen.Moment Polynomial
variable {B : Subgroup (V ≃ₗ[ℂ] V)} {χ : B →* ℂ}
omit [FiniteDimensional ℂ V]

theorem expand {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ι → Type*}
    [∀ i, Group (G i)] (χ : (∀ i, G i) →* ℂ) (r : ∀ i, G i) :
    χ r = ∏ i, χ (Pi.mulSingle i (r i)) := by
  let μ : (∀ i, G i) →* ℂ :=
    { toFun := fun q ↦ ∏ i, χ (Pi.mulSingle i (q i))
      map_one' := by simp
      map_mul' := by
        intro p q
        simp only [Pi.mul_apply,Pi.mulSingle_mul,map_mul,Finset.prod_mul_distrib] }
  suffices χ = μ from DFunLike.congr_fun this r
  apply MonoidHom.pi_ext
  intro i g
  change _ = ∏ j, χ (Pi.mulSingle j (Pi.mulSingle i g j))
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _),Pi.mulSingle_eq_same]
  intro j _ hj
  rw [Pi.mulSingle_eq_of_ne hj,Pi.mulSingle_one,map_one]

omit [FiniteDimensional ℂ W] in
theorem affine {D : Subgroup (W ≃ₗ[ℂ] W)} (j : D →* B)
    (L : Module.End ℂ W →ₗ[ℂ] Module.End ℂ V)
    (hl : ∀ g, (j g).val.toLinearMap = 1 + L (g.val.toLinearMap - 1)) (p : Poly V) :
    ∃ q : Poly W, ∀ g, ev (j g).val.toLinearMap p = ev g.val.toLinearMap q := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨MvPolynomial.C c,fun g ↦ by simp [ev]⟩
  | add p q ih ih' =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy⟩ := ih'
    exact ⟨x+y,fun g ↦ by rw [map_add,map_add,hx,hy]⟩
  | mul_X p φ ih =>
    obtain ⟨x,hx⟩ := ih
    refine ⟨x * (MvPolynomial.C (φ 1) + (MvPolynomial.X (φ ∘ₗ L) -
      MvPolynomial.C (φ (L 1)))),fun g ↦ ?_⟩
    rw [map_mul,map_mul,hx,hl]
    simp [ev]

omit [FiniteDimensional ℂ W] in
theorem AlgebraicOn.pull {D : Subgroup (W ≃ₗ[ℂ] W)} (h : AlgebraicOn χ) (j : D →* B)
    (L : Module.End ℂ W →ₗ[ℂ] Module.End ℂ V)
    (hl : ∀ g, (j g).val.toLinearMap = 1 + L (g.val.toLinearMap - 1)) :
    AlgebraicOn (χ.comp j) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := affine j L hl p
  exact ⟨q,fun g ↦ (hp _).trans (hq g)⟩

end Levi
namespace Frame
variable (H : Frame A)
omit [FiniteDimensional ℂ V]

def factor (i : Fin l) : (A.M i).space.complexK →* isotropy C H.X :=
  H.insert.comp (MonoidHom.mulSingle (fun j ↦ (A.M j).space.complexK) i)

def replace (i : Fin l) : Module.End ℂ (A.M i).V →ₗ[ℂ] Module.End ℂ V where
  toFun p := H.e.conj
    { toFun := fun v ↦ Pi.single i (fun j ↦ p (v i j))
      map_add' := by
        intro v w
        funext j k
        by_cases h : j = i
        · subst j; simp
        simp [Pi.single_eq_of_ne h]
      map_smul' := by
        intro c v
        funext j k
        by_cases h : j = i
        · subst j; simp
        simp [Pi.single_eq_of_ne h] }
  map_add' := by
    intro p q
    rw [← map_add]
    apply congrArg H.e.conj
    apply LinearMap.ext
    intro v
    funext j k
    by_cases h : j = i
    · subst j; simp
    simp [Pi.single_eq_of_ne h]
  map_smul' := by
    intro c p
    rw [RingHom.id_apply,← map_smul]
    apply congrArg H.e.conj
    apply LinearMap.ext
    intro v
    funext j k
    by_cases h : j = i
    · subst j; simp
    simp [Pi.single_eq_of_ne h]

theorem factor_affine (i : Fin l) (r : (A.M i).space.complexK) :
    (H.factor i r).val.toLinearMap = 1 + H.replace i (r.val.toLinearMap - 1) := by
  apply LinearMap.ext
  intro v
  obtain ⟨v,rfl⟩ := H.e.surjective v
  change H.block (Pi.mulSingle i r) (H.e v) =
    H.e v + H.e (Pi.single i (fun j ↦ r.val ((H.e.symm (H.e v)) i j) - H.e.symm (H.e v) i j))
  rw [H.block_apply,H.e.symm_apply_apply,← map_add]
  apply congrArg H.e
  funext j k
  rw [StringFamily.apply]
  by_cases h : j = i
  · subst j; simp
  rw [Pi.mulSingle_eq_of_ne h,Pi.add_apply,Pi.single_eq_of_ne h,add_zero]
  rfl

variable {H} {χ : isotropy C H.X →* ℂ}

theorem factor_algebraic (h : Levi.AlgebraicOn χ) (i : Fin l) :
    Levi.AlgebraicOn (χ.comp (H.factor i)) :=
  h.pull _ (H.replace i) (H.factor_affine i)

theorem factors (h : Levi.AlgebraicOn χ) (g : isotropy C H.X) :
    χ g = ∏ i, χ (H.factor i (H.retract g i)) := by
  obtain ⟨z,hz,hn,he⟩ := H.decomposition g
  conv_lhs => rw [he,map_mul,h.trivial (g := z) ⟨_,hn⟩,mul_one]
  exact Levi.expand (χ.comp H.insert) (H.retract g)

end Frame

end BMSZ.ClassicalSpace.PolarOrbit.Graded

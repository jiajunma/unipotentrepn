import CombUnipotent.Analysis.IntegralFockMean

/-! # The constant term is the Reynolds functional on every rank cone -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Covariants
open Module BMSZ.Orbit MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V G : Type*} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : Cover G Q} {xs : DualPart}

private theorem null_average {r : Dual ℂ (G → ℂ)}
    (hr : ∀ c, r (fun _ ↦ c) = c)
    (hi : ∀ f, MatrixMap s f → ∀ g, r (fun h ↦ f (g*h)) = r f)
    {p : Poly V} {f : G → Poly V} (hf : MatrixMap s f)
    (he : ∀ g x, ev x (f g) = ev ((s.rep g⁻¹).conj x) p) {q : Poly V}
    (hq : ∀ φ : Dual ℂ (Poly V), φ q = r (fun g ↦ φ (f g))) :
    q - C (ev 0 p) ∈ Polarized.output Q xs := by
  let E (x : Module.End ℂ V) := (LinearMap.proj x).comp (evaluates V)
  have h (x) : ev x q = r (fun g ↦ ev x (f g)) := hq (E x)
  have h₀ : ev 0 q = ev 0 p := by simp only [h,he,map_zero,hr]
  rw [← h₀]
  apply null_constant
  intro k hk x
  obtain ⟨t,rfl⟩ := s.onto _ hk
  rw [h,h]
  refine Eq.trans ?_ (hi _ (hf.post (E x)) t⁻¹)
  apply congrArg r
  funext g
  change ev _ (f g) = ev x (f (t⁻¹*g))
  rw [he,he,mul_inv_rev,inv_inv,map_mul]
  rfl

theorem null_reynolds (s : Cover G Q) (xs : DualPart) :
    ∃ r : Dual ℂ (G → ℂ), (∀ c, r (fun _ ↦ c) = c) ∧
      ∀ (p : Poly V) (L : Dual ℂ (Poly V)),
        (∀ q ∈ Polarized.output Q xs, L q = 0) →
        MatrixMap s (fun g ↦ L (translates s p g)) ∧
        r (fun g ↦ L (translates s p g)) = L (C (ev 0 p)) := by
  obtain ⟨r,hr,hi⟩ := MatrixMap.reynolds s
  refine ⟨r,hr,fun p L hL ↦ ?_⟩
  obtain ⟨f,hf,he⟩ := representative s p
  obtain ⟨q,hq⟩ := hf.value r
  have he' (g) : L (translates s p g) = L (f g) := by
    rw [← sub_eq_zero,← map_sub]
    apply hL
    intro x _ _
    rw [map_sub,he,translates,conjugate_eval,sub_self]
  simp only [he']
  refine ⟨hf.post _,?_⟩
  rw [← hq,← sub_eq_zero,← map_sub]
  exact hL _ (null_average hr hi hf he hq)

theorem compact_constant {K : Type*} (j : K → G)
    (hj : ∀ k ∈ Q.compactGroup, ∃ g, s.rep (j g) = k) {f : G → ℂ} (hf : MatrixMap s f)
    {c : ℂ} (he : ∀ k, f (j k) = c) (g : G) : f g = c := by
  obtain ⟨P,hP,hp⟩ := hf
  rw [← hp]
  apply hP.compact_eq Q c _ _ (s.compact g)
  intro k hk
  obtain ⟨t,rfl⟩ := hj k hk
  rw [hp,he]

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Covariants

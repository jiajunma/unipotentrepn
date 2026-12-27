import CombUnipotent.Analysis.IntegralCycleReflectionRealized

/-! # Positive-grade determinant and the complex compact square-root cover -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.SquareRoot
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open InductionStep Symplectic PolynomialImage
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (C : ClassicalSpace V) (k : Kind)

open Symplectic.OrthogonalSum in
theorem positive_det (g : C.realGroup) (hg : g.val ∈ C.compactGroup) :
    LinearMap.det (positive C g) = gradeDet C g.val 1 := by
  have hs := Characters.stable (C := C) (g := g.val) ⟨hg.1.1,hg.2⟩ 1
  have hp (v : V) (h : v ∈ C.S.eigenspace 1) : positive C g v = g.val v := by
    have hv : C.S v = v := by simpa using Module.End.mem_eigenspace_iff.mp h
    rw [pos_apply,plus_fixed C hv,minus_kills C hv,add_zero]
  have hn (v : V) (h : v ∈ C.S.eigenspace (-1)) : positive C g v = v := by
    have hv : C.S v = -v := by simpa using Module.End.mem_eigenspace_iff.mp h
    rw [pos_apply,plus_kills C hv,minus_fixed C hv,map_zero,zero_add]
  have h₁ : ∀ v ∈ C.S.eigenspace 1, positive C g v ∈ C.S.eigenspace 1 :=
    fun v h ↦ (hp v h).symm ▸ hs v h
  have h₂ : ∀ v ∈ C.S.eigenspace (-1), positive C g v ∈ C.S.eigenspace (-1) :=
    fun v h ↦ (hn v h).symm ▸ h
  have hp' : (positive C g).restrict h₁ = hs.auto.toLinearMap :=
    LinearMap.ext fun v ↦ Subtype.ext (hp v v.prop)
  have hn' : (positive C g).restrict h₂ = LinearMap.id :=
    LinearMap.ext fun v ↦ Subtype.ext (hn v v.prop)
  rw [LinearMap.det_eq_det_restrict_mul_of_isCompl C.grading_isCompl h₁ h₂,
    hp',hn',LinearMap.det_id,mul_one,gradeDet,hs.det]

def delta : C.complexK →* ℂ where
  toFun g := gradeDet C g.val 1
  map_one' := detOn_id (fun _ _ ↦ rfl)
  map_mul' g h := Characters.detOn_mul (Characters.stable g.prop 1) (Characters.stable h.prop 1)

def scalar : C.complexK × ℂˣ →* ℂ := (Units.coeHom ℂ).comp (MonoidHom.snd _ _)

/-- The kernel has order two only in the metaplectic case, including at rank zero. -/
def group : Subgroup (C.complexK × ℂˣ) :=
  if k = .M then (scalar C ^ 2).eqLocus ((delta C).comp (MonoidHom.fst _ _))
  else (scalar C).eqLocus 1

def projection : group C k →* C.complexK :=
  (MonoidHom.fst _ _).comp (group C k).subtype

def root : group C k →* ℂ := (scalar C).comp (group C k).subtype

theorem mem (g : C.complexK) (z : ℂˣ) :
    (g,z) ∈ group C k ↔ if k = .M then (z : ℂ)^2 = delta C g else (z : ℂ) = 1 := by
  unfold group
  split <;> rfl

theorem relation (x : group C k) :
    if k = .M then root C k x ^ 2 = delta C (projection C k x) else root C k x = 1 :=
  (mem C k x.val.1 x.val.2).mp x.prop

theorem square (hm : k = .M) (x : group C k) :
    root C k x ^ 2 = delta C (projection C k x) := by
  simpa only [hm,ite_true] using relation C k x

theorem trivial (hm : k ≠ .M) : root C k = 1 := by
  ext x
  simpa only [ite_eq_right hm,MonoidHom.one_apply] using relation C k x

theorem onto : Function.Surjective (projection C k) := by
  intro g
  by_cases hm : k = .M
  · obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (delta C g) (show 0 < 2 by decide)
    have hn : z ≠ 0 := by
      intro h
      apply char_nonzero (delta C) g
      rw [← hz,h,zero_pow (by decide : 2 ≠ 0)]
    exact ⟨⟨(g,Units.mk0 z hn),(mem _ _ _ _).mpr (by rw [ite_eq_left hm]; exact hz)⟩,rfl⟩
  exact ⟨⟨(g,1),(mem _ _ _ _).mpr (by rw [ite_eq_right hm]; rfl)⟩,rfl⟩

theorem ext {x y : group C k} (hp : projection C k x = projection C k y)
    (hr : root C k x = root C k y) : x = y :=
  Subtype.ext (Prod.ext hp (Units.ext hr))

def linear (h : k ≠ .M) : group C k ≃* C.complexK :=
  MulEquiv.ofBijective (projection C k)
    ⟨fun _ _ he ↦ ext C k he (by rw [trivial C k h];rfl),onto C k⟩

def line : group C k →* ℂ :=
  if k = .M then root C k else (delta C).comp (projection C k)

def cover (e : ℤ) : PolarOrbit.Cover (group C k) C where
  rep := C.complexK.subtype.comp (projection C k)
  compact g := (projection C k g).prop
  onto g hg := by
    obtain ⟨z,h⟩ := onto C k ⟨g,hg⟩
    exact ⟨z,congrArg Subtype.val h⟩
  vacuum :=
    { toFun := fun g ↦ line C k g ^ e
      map_one' := by rw [map_one,one_zpow]
      map_mul' := fun g h ↦ by rw [map_mul,mul_zpow] }

theorem vacuum (e : ℤ) (x : group C k) :
    (cover C k e).vacuum x = line C k x ^ e := rfl

def deck : group C .M :=
  ⟨(1,-1),(mem C .M _ _).mpr (by simp)⟩

theorem deck_nontrivial : deck C ≠ 1 := by
  intro h
  have he := congrArg (root C .M) h
  rw [map_one] at he
  exact (by norm_num : (-1 : ℂ) ≠ 1) he

theorem deck_central (x : group C .M) : deck C * x = x * deck C := by
  apply ext C .M
  · rw [map_mul,map_mul,show projection C .M (deck C) = 1 from rfl,one_mul,mul_one]
  rw [map_mul,map_mul,mul_comm]

theorem kernel (x : group C .M) :
    projection C .M x = 1 ↔ x = 1 ∨ x = deck C := by
  constructor
  · intro h
    have hsq := square C .M rfl x
    rw [h,map_one] at hsq
    rcases sq_eq_one_iff.mp hsq with e|e
    · exact Or.inl (ext C .M (h.trans (map_one _).symm) (e.trans (map_one _).symm))
    exact Or.inr (ext C .M h e)
  rintro (rfl|rfl)
  · exact map_one _
  rfl

theorem deck_power (e : ℤ) :
    (cover C .M e).vacuum (deck C) = (-1 : ℂ)^e := rfl

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.SquareRoot

import CombUnipotent.Orbit.RealShape

/-! # Imaginary real points of a specified complex special orbit -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {T X Y : Module.End ℂ V} {xs : DualPart}

/-- The intersection of i times the real Lie algebra with the complex orbit of T. -/
abbrev ImaginaryMatrices (C : ClassicalSpace V) (T : Module.End ℂ V) :=
  {S : Module.End ℂ V // (∃ X, RealElement C X ∧ Complex.I • X = S) ∧ SpecialOrbit C T S}

namespace ImaginaryMatrices

def Same (x y : ImaginaryMatrices C T) :=
  ∃ f ∈ C.realGroup, ∀ v, y.val (f v) = f (x.val v)

def classes (C : ClassicalSpace V) (T : Module.End ℂ V) : Setoid (ImaginaryMatrices C T) where
  r := Same
  iseqv := {
    refl := fun x ↦ ⟨1,C.realGroup.one_mem,fun _ ↦ rfl⟩
    symm := by
      rintro x y ⟨f,hf,hi⟩
      refine ⟨f⁻¹,C.realGroup.inv_mem hf,fun v ↦ ?_⟩
      obtain ⟨v,rfl⟩ := f.surjective v
      change x.val (f.symm (f v)) = f.symm (y.val (f v))
      rw [hi,f.symm_apply_apply,f.symm_apply_apply]
    trans := by
      rintro x y z ⟨f,hf,hi⟩ ⟨g,hg,hj⟩
      refine ⟨g*f,C.realGroup.mul_mem hg hf,fun v ↦ ?_⟩
      change z.val (g (f v)) = g (f (x.val v))
      rw [hj,hi] }

theorem special [FiniteDimensional ℂ V] (h : C.ε * C.d = -1) (x y : ImaginaryMatrices C T) :
    x.Same y ↔ RealSpecial C x.val y.val := by
  constructor
  · rintro ⟨f,hf,hi⟩
    exact ⟨f,hf,fun _ ↦ det_quaternionic h hf,hi⟩
  · rintro ⟨f,hf,_,hi⟩
    exact ⟨f,hf,hi⟩

end ImaginaryMatrices

abbrev ImaginaryClasses (C : ClassicalSpace V) (T : Module.End ℂ V) :=
  Quotient (ImaginaryMatrices.classes C T)

theorem columns_smul {a : ℂ} (ha : a ≠ 0) : HasColumns (a • X) xs ↔ HasColumns X xs := by
  apply forall_congr'
  intro i
  rw [powerRank,smul_pow a X i,range_smul _ _ (pow_ne_zero i ha)]
  rfl

/-- A single complex special orbit with the indicated power ranks. -/
structure SingleOrbit (C : ClassicalSpace V) (T : Module.End ℂ V) (xs : DualPart) : Prop where
  skew : T ∈ C.g
  shape : HasColumns T xs
  full : ∀ X ∈ C.g, HasColumns X xs → SpecialOrbit C T X

namespace SingleOrbit

theorem of_symplectic [FiniteDimensional ℂ V] (he : C.ε = -1)
    (ht : T ∈ C.g) (hc : HasColumns T xs) : SingleOrbit C T xs := by
  refine ⟨ht,hc,fun X hx hk ↦ ?_⟩
  obtain ⟨f,hf,hi⟩ := (nilpotent_isometry rfl ht hx hc).mpr hk
  exact ⟨f,hf,by intro he'; norm_num [he] at he',hi⟩

theorem of_odd [FiniteDimensional ℂ V] (hn : ¬EvenRows xs) (ht : T ∈ C.g)
    (hc : HasColumns T xs) : SingleOrbit C T xs :=
  ⟨ht,hc,fun _ hx ↦ (special_of_odd ht hx hc hn).mpr⟩

theorem empty [FiniteDimensional ℂ V] (ht : T ∈ C.g)
    (hc : HasColumns T []) : SingleOrbit C T [] := by
  have : Subsingleton V := Module.finrank_zero_iff.mp hc.size.symm
  refine ⟨ht,hc,fun X _ _ ↦ ⟨1,C.isometryGroup.one_mem,fun _ ↦ det_id,fun v ↦ ?_⟩⟩
  exact Subsingleton.elim _ _

variable (h : SingleOrbit C T xs)

def mulI : RealMatrices C xs ≃ ImaginaryMatrices C T := by
  refine Equiv.ofBijective (fun x ↦ ⟨Complex.I • x.val,⟨x.val,x.property.1,rfl⟩,
    h.full _ (C.g.smul_mem _ x.property.1.skew) ((columns_smul Complex.I_ne_zero).mpr x.property.2)⟩)
    ⟨?_,?_⟩
  · intro x y he
    exact Subtype.ext (smul_right_injective _ Complex.I_ne_zero (congrArg Subtype.val he))
  · rintro ⟨_,⟨X,hx,rfl⟩,hs⟩
    exact ⟨⟨X,hx,(columns_smul Complex.I_ne_zero).mp (hs.columns h.shape)⟩,rfl⟩

theorem same (x y : RealMatrices C xs) : x.Same y ↔ (h.mulI x).Same (h.mulI y) := by
  apply exists_congr
  intro f
  apply and_congr_right
  intro _
  apply forall_congr'
  intro v
  change y.val (f v) = f (x.val v) ↔ Complex.I • y.val (f v) = f (Complex.I • x.val v)
  rw [map_smul,(smul_right_injective V Complex.I_ne_zero).eq_iff]

def imaginary [FiniteDimensional ℂ V] : RealClasses C xs ≃ ImaginaryClasses C T :=
  Quotient.congr h.mulI h.same

end SingleOrbit
end BMSZ.Orbit

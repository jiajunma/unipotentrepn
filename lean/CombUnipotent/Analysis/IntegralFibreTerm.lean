import CombUnipotent.Analysis.IntegralFibrePartner

/-! # Local terms of Proposition 8.12 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open Module
open scoped Classical

universe u g w
variable {G H : Type*} [Group G] {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {A M : Type u} [CommRing A] [Algebra ℂ A]
  [Algebra (Poly V) A] [Algebra (Poly W) A]
  [SMulCommClass (Poly V) (Poly W) A] [SMulCommClass (Poly V) ℂ A]
  [IsScalarTower ℂ (Poly W) A] [IsScalarTower ℂ (Poly V) A]
  [AddCommGroup M] [Module (Poly V) M] [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  {a : G → A → A} {u : G → M →+ M} {x : Module.End ℂ W}
  {I : Ideal (Poly V)} {J : Ideal (Poly W)} {b : TargetMove (Poly V) (Poly W) H a}
  {C : Type*} [AddCommGroup C]

/-- The class of a stabilizer representation depends only on its linear
equivalence class. -/
structure ClassOf (K C : Type*) [AddCommGroup C] where
  value : ∀ {F : Type u} [AddCommGroup F] [Module ℂ F], (K → F → F) → C
  zero : ∀ {F : Type u} [AddCommGroup F] [Module ℂ F] [Subsingleton F] (t : K → F → F),
    value t = 0
  equiv : ∀ {F E : Type u} [AddCommGroup F] [Module ℂ F] [AddCommGroup E] [Module ℂ E]
    {t : K → F → F} {r : K → E → E}, ∀ f : F ≃ₗ[ℂ] E,
      (∀ k x, f (t k x) = r k (f x)) → value t = value r

variable {K : Type*} {i : K → H} {ω : ClassOf.{u} K C}

/-- The geometric term comes from the source stabilizer at a point
over x, or is zero for an empty joint fibre. -/
inductive Term (b : TargetMove (Poly V) (Poly W) H a) (u : G → M →+ M)
    (I : Ideal (Poly V)) (x : Module.End ℂ W) (i : K → H) (ω : ClassOf.{u} K C) : C → Prop
  | missing (he : I.map (algebraMap (Poly V) A) ⊔
      (point x).asIdeal.map (algebraMap (Poly W) A) = ⊤) : Term b u I x i ω 0
  | over {L : Type g} [Group L] {y : Module.End ℂ V} {φ : A →ₗ[ℂ] ℂ}
      {σ : L →* Module.End ℂ (Fibre M y)}
      {ρ : G →* Module.End ℂ (tensorFibre x (Poly V) A M)}
      {h : Above φ x y} (d : Transitive a u h ρ σ)
      (r : ∀ k, Partner b u φ σ (i k)) :
      Term b u I x i ω (ω.value fun k z ↦ (r k).descended z)

theorem Term.compute {c : C} (hc : Term b u I x i ω c) (hi : I ≤ Module.annihilator (Poly V) M)
    (hf : Fixes b i x) : ω.value (hf.target u) = c := by
  cases hc with
  | missing he =>
    have := empty_fibre (diagonal (Poly V) (Poly W) a u).mkQ_surjective hi he
    exact ω.zero _
  | over d r =>
    exact ω.equiv d.fibreEquiv (fun k ↦ Partner.intertwines d hf k (r k))

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre

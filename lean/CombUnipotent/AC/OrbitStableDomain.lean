import CombUnipotent.AC.OrbitDetectSupport

/-! # Remembering an equivariant domain in the closed inclusion argument
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

universe w

variable {R : Type} [Ring R] {D S : ModuleCat.{0} R → Prop}
    {X Y : ModuleCat.{0} R}

/-- A domain of operator modules, for example those with rational action
of the compact cover. Extensions in the ambient module category need
not preserve the domain. -/
def stableDomain (D : ModuleCat.{0} R → Prop) : Prop :=
  subquotients D ∧
    (∀ X Y : ModuleCat.{0} R, D X → D Y → D (ModuleCat.of R (X × Y))) ∧
    ∀ X : ModuleCat.{0} R, Subsingleton X → D X

theorem stableDomain.inter (hd : stableDomain D) (hs : stableDomain S) :
    stableDomain (fun X ↦ D X ∧ S X) :=
  ⟨intersection_parts hd.1 hs.1,
    fun X Y h k ↦ ⟨hd.2.1 X Y h.1 k.1,hs.2.1 X Y h.2 k.2⟩,
    fun X h ↦ ⟨hd.2.2 X h,hs.2.2 X h⟩⟩

theorem sameClass.mono (eq : sameClass.{w} D X Y) (i : ∀ X, D X → S X) :
    sameClass.{w} S X Y := by
  intro G _ v hv
  exact eq G v ⟨hv.1,fun M h ↦ hv.2 M (i M h)⟩

variable {k B : Type} [Field k] [IsAlgClosed k] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] [Algebra k R] (ι : B →ₐ[k] R)
    {Γ : Type} (ρ : Γ → B →ₐ[k] B) (u : Γ → Rˣ)
    (hu : ∀ g a, ι (ρ g a) = (u g : R) * ι a * (↑(u g)⁻¹ : R))
    {T U Z : Set (B →ₐ[k] k)} {F : Finset (Set (B →ₐ[k] k))}

/-- Choose the equivariance condition before imposing the support bound. -/
def withinSet (D : ModuleCat.{0} R → Prop) (Z : Set (B →ₐ[k] k))
    (X : ModuleCat.{0} R) : Prop :=
  D X ∧ onSet ι Z X

theorem within_stable (hd : stableDomain D) (Z : Set (B →ₐ[k] k)) :
    stableDomain (withinSet ι D Z) := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  exact hd.inter (S := onSet ι Z) ⟨onSet_parts ι Z,onSet_product ι Z,onSet_zero ι Z⟩

end BMSZ.AC.Orbit

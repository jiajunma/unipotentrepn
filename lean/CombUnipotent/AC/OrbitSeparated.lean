import CombUnipotent.AC.OrbitGenericLength
import CombUnipotent.AC.OrbitClosedClass

/-! # Removing a separated orbit without assuming a length function
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

universe w

variable {k B R : Type} [Field k] [IsAlgClosed k] [CommRing B] [Algebra k B] [Ring R] [Algebra k R]
    (ι : B →ₐ[k] R)
variable {Γ : Type} (ρ : Γ → B →ₐ[k] B) (u : Γ → Rˣ)
    (hu : ∀ g a, ι (ρ g a) = (u g : R) * ι a * (↑(u g)⁻¹ : R))

variable [IsNoetherianRing B] {D : ModuleCat.{0} R → Prop}
    (hd : subquotients D) (hfin : ∀ X, D X → finiteOver ι X)

variable {X Y : ModuleCat.{0} R}

include hu hd hfin in
theorem remove_separated_orbit (Z : Set (B →ₐ[k] k)) (x : B →ₐ[k] k) (hx : x ∈ Z)
    (hbound : ∀ X, D X → equations Z ≤ (coordinateIdeal ι X).radical)
    (b : B) (hb : x b ≠ 0) (ho : ∀ y ∈ Z, y b ≠ 0 → ∃ g, y = x.comp (ρ g))
    (hp : ∀ U V : ModuleCat.{0} R, D U → D V → D (ModuleCat.of R (U × V)))
    (hz : ∀ U : ModuleCat.{0} R, Subsingleton U → D U)
    (xa : complement ι x D X) (ya : complement ι x D Y)
    (eq : sameClass.{w} D X Y) : sameClass.{w} (complement ι x D) X Y := by
  obtain ⟨_,_,_,hl⟩ := generic_length ι ρ u hu hd hfin Z x hx hbound b hb ho
  exact remove_point_orbit ι x hd hfin hp hz hl xa ya eq

end BMSZ.AC.Orbit

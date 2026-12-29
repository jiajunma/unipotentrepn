import CombUnipotent.AC.OrbitComplement

/-! # Global scalar comparison on modules missing a point
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] {G : Type*} [AddCommGroup G] {v : ModuleCat.{0} R → G}
    {D S : ModuleCat.{0} R → Prop} {X Y Z : ModuleCat.{0} R} {d e : G}


/-- Agreement of open isomorphisms into an elementary target after a
global automorphism, up to an image supported on the complement. -/
def scalarComparison (D S : ModuleCat.{0} R → Prop) : Prop :=
  ∀ Y : ModuleCat.{0} R, D Y → elementary S Y →
    ∀ U : ModuleCat.{0} R, D U → ∀ f g : U →ₗ[R] Y, away S f → away S g →
      ∃ a : Y ≃ₗ[R] Y, S (ModuleCat.of R (f - a.toLinearMap.comp g).range)

variable {k B : Type} [Field k] [IsAlgClosed k] [CommRing B] [Algebra k B] [Algebra k R]
    (ι : B →ₐ[k] R) (x : B →ₐ[k] k)

theorem scalar_at (hd : subquotients D) (hfin : ∀ U, D U → finiteOver ι U) :
    scalarComparison D (complement ι x D) :=
  fun _ hy ht ↦ complement_comparison ι x hd hfin hy ht

theorem unique_at (hd : subquotients D) (hfin : ∀ U, D U → finiteOver ι U)
    (hp : ∀ U V : ModuleCat.{0} R, D U → D V → D (ModuleCat.of R (U × V)))
    (hz : ∀ U : ModuleCat.{0} R, Subsingleton U → D U)
    (h : additive (complement ι x D) v) (hx : D X) (hy : D Y)
    (ht : elementary (complement ι x D) Y)
    (a : compares D (complement ι x D) v X Y d)
    (b : compares D (complement ι x D) v X Y e) : d = e :=
  compares.unique hd (complement_parts ι x hd) (complement_extensions ι x) hp
    (complement_zero ι x hz) h hx hy (scalar_at ι x hd hfin Y hy ht) a b

end BMSZ.AC.Orbit

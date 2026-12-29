import CombUnipotent.AC.OrbitRetraction

/-! # A closed inclusion for equivariant classes by removing an open orbit
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

universe u

variable {R : Type} [Ring R] {G : Type*} [AddCommGroup G] {v : ModuleCat.{0} R → G}
    {D S : ModuleCat.{0} R → Prop} {X Y Z : ModuleCat.{0} R} {d e : G}


/-- Equality tested by all functions additive on the indicated class.
This is the universal property of the group with exact relations. -/
def sameClass (D : ModuleCat.{0} R → Prop) (X Y : ModuleCat.{0} R) : Prop :=
  ∀ (A : Type u) [AddCommGroup A] (v : ModuleCat.{0} R → A), additive D v → v X = v Y

variable {l : ModuleCat.{0} R → ℕ}

theorem remove_open (hd : subquotients D) (hs : subquotients S)
    (he : extensionsIn D S)
    (hp : ∀ U V : ModuleCat.{0} R, D U → D V → D (ModuleCat.of R (U × V)))
    (hz : ∀ U : ModuleCat.{0} R, Subsingleton U → S U)
    (hc : scalarComparison D S) (hl : openLength D S l)
    (hx : D X) (hy : D Y) (xa : S X) (ya : S Y)
    (eq : sameClass.{u} D X Y) : sameClass.{u} S X Y := by
  intro A _ v h
  have a := eq A (extend D S v) (extend_reading hd hs he hp hz h hc hl)
  rwa [extend_small hd hs he hp hz h hc hl hx xa, extend_small hd hs he hp hz h hc hl hy ya] at a

variable {k B : Type} [Field k] [IsAlgClosed k] [CommRing B] [Algebra k B] [Algebra k R]
    (ι : B →ₐ[k] R) (x : B →ₐ[k] k)

theorem remove_point_orbit (hd : subquotients D) (hfin : ∀ U, D U → finiteOver ι U)
    (hp : ∀ U V : ModuleCat.{0} R, D U → D V → D (ModuleCat.of R (U × V)))
    (hz : ∀ U : ModuleCat.{0} R, Subsingleton U → D U)
    (hl : openLength D (complement ι x D) l)
    (hx : complement ι x D X) (hy : complement ι x D Y)
    (eq : sameClass.{u} D X Y) : sameClass.{u} (complement ι x D) X Y :=
  remove_open hd (complement_parts ι x hd) (complement_extensions ι x) hp
    (complement_zero ι x hz) (scalar_at ι x hd hfin) hl hx.1 hy.1 hx hy eq

end BMSZ.AC.Orbit

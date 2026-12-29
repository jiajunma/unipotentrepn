import CombUnipotent.AC.OrbitReading

/-! # Subquotients and extensions inside a specified class of modules
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] {D S : ModuleCat.{0} R → Prop}
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Stability under isomorphisms, submodules and quotients. -/
def subquotients (D : ModuleCat.{0} R → Prop) : Prop :=
  (∀ {X Y : ModuleCat.{0} R}, (X ≃ₗ[R] Y) → D X → D Y) ∧
  ∀ X : ModuleCat.{0} R, D X → ∀ U : Submodule R X,
    D (ModuleCat.of R U) ∧ D (ModuleCat.of R (X ⧸ U))

/-- Closure under extensions whose middle object is already in the ambient
class. This avoids assuming that extensions of arbitrary operator modules
preserve rationality of the group action. -/
def extensionsIn (D S : ModuleCat.{0} R → Prop) : Prop :=
  ∀ X : ModuleCat.{0} R, D X → ∀ U : Submodule R X,
    S (ModuleCat.of R U) → S (ModuleCat.of R (X ⧸ U)) → S X

theorem iso_member (h : subquotients S) (e : M ≃ₗ[R] N) :
    S (ModuleCat.of R M) → S (ModuleCat.of R N) :=
  h.1 (X := ModuleCat.of R M) (Y := ModuleCat.of R N) e

theorem sub_member (h : subquotients S) (hm : S (ModuleCat.of R M)) (U : Submodule R M) :
    S (ModuleCat.of R U) :=
  (h.2 _ hm U).1

theorem quot_member (h : subquotients S) (hm : S (ModuleCat.of R M)) (U : Submodule R M) :
    S (ModuleCat.of R (M ⧸ U)) :=
  (h.2 _ hm U).2

theorem smaller (h : subquotients S) {U V : Submodule R M} (hU : U ≤ V)
    (hv : S (ModuleCat.of R V)) : S (ModuleCat.of R U) :=
  iso_member h (Submodule.comapSubtypeEquivOfLe hU)
    (sub_member h hv (U.comap V.subtype))

theorem image_member (h : subquotients S) (f : M →ₗ[R] N)
    (hm : S (ModuleCat.of R M)) : S (ModuleCat.of R f.range) :=
  iso_member h f.quotKerEquivRange (quot_member h hm f.ker)

theorem quotient_of_map (h : subquotients S) (f : M →ₗ[R] N)
    (hn : S (ModuleCat.of R N)) : S (ModuleCat.of R (M ⧸ f.ker)) :=
  iso_member h f.quotKerEquivRange.symm (sub_member h hn f.range)

end BMSZ.AC.Orbit

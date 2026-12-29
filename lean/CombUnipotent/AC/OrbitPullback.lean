import CombUnipotent.AC.OrbitFirst
import CombUnipotent.AC.OrbitSecond
import CombUnipotent.AC.OrbitSquare
import CombUnipotent.AC.OrbitExtension

/-! # Base change of open isomorphisms along arbitrary maps
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R M N P : Type} [Ring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]
    (f : M →ₗ[R] P) (g : N →ₗ[R] P)

variable {S : ModuleCat.{0} R → Prop}

theorem away_first (hs : subquotients S) (h : away S g) :
    away S ((LinearMap.fst R M N).domRestrict (f.coprod (-g)).ker) := by
  let a := ((LinearMap.fst R M N).domRestrict (f.coprod (-g)).ker)
  let b := ((LinearMap.snd R M N).domRestrict (f.coprod (-g)).ker)
  constructor
  · let i := b.domRestrict a.ker
    have hi : Function.Injective i := by
      intro u v he
      apply Subtype.ext
      apply Subtype.ext
      have eq : a u.val = a v.val :=
        (show a u.val = 0 from u.prop).trans (show a v.val = 0 from v.prop).symm
      exact Prod.ext eq he
    have sub : i.range ≤ g.ker := by
      rintro _ ⟨u, rfl⟩
      change g (b u.val) = 0
      have e := DFunLike.congr_fun (square f g) u.val
      change f (a u.val) = g (b u.val) at e
      rw [← e, show a u.val = 0 from u.prop, map_zero]
    exact iso_member hs (LinearEquiv.ofInjective i hi).symm (smaller hs sub h.1)
  · rw [first_range]
    exact preimage_quotient hs f _ h.2

theorem away_second (hs : subquotients S) (h : away S f) :
    away S ((LinearMap.snd R M N).domRestrict (f.coprod (-g)).ker) := by
  let a := ((LinearMap.snd R M N).domRestrict (f.coprod (-g)).ker)
  let b := ((LinearMap.fst R M N).domRestrict (f.coprod (-g)).ker)
  constructor
  · let i := b.domRestrict a.ker
    have hi : Function.Injective i := by
      intro u v he
      apply Subtype.ext
      apply Subtype.ext
      have eq : a u.val = a v.val :=
        (show a u.val = 0 from u.prop).trans (show a v.val = 0 from v.prop).symm
      exact Prod.ext he eq
    have sub : i.range ≤ f.ker := by
      rintro _ ⟨u, rfl⟩
      change f (b u.val) = 0
      have e := DFunLike.congr_fun (square f g).symm u.val
      change g (a u.val) = f (b u.val) at e
      rw [← e, show a u.val = 0 from u.prop, map_zero]
    exact iso_member hs (LinearEquiv.ofInjective i hi).symm (smaller hs sub h.1)
  · rw [second_range]
    exact preimage_quotient hs g _ h.2

end BMSZ.AC.Orbit

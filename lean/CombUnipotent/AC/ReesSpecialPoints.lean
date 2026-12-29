import CombUnipotent.AC.ReesSpecialSupport
import CombUnipotent.AC.ReesRestriction
import CombUnipotent.AC.OrbitPointSet

/-! # Specialization meets the coordinate support with the parameter hyperplane
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Orbit
open scoped Classical

variable {k B A : Type} [Field k] [CommRing B] [Algebra k B] [Ring A] [Algebra k A]
    (ι : B →ₐ[k] A) (X : ModuleCat.{0} A) (t : B) (f : End A X)

theorem special_points (h : ∀ z : X, f z = ι t • z) (hf : finiteOver ι X)
    (x : B →ₐ[k] k) :
    x ∈ points ι (ModuleCat.of A (X ⧸ f.range)) ↔ x ∈ points ι X ∧ x t = 0 := by
  let Z := underlying ι.toRingHom X
  let Y := ModuleCat.of A (X ⧸ f.range)
  let q := forgetMap ι.toRingHom (X := X) (Y := Y) f.range.mkQ
  have hq : Function.Surjective q := f.range.mkQ_surjective
  have hk : ∀ y : Z, q y = 0 ↔ ∃ z : Z, t • z = y := by
    change ∀ y : X, f.range.mkQ y = 0 ↔ ∃ z : X, ι t • z = y
    intro y
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨fun ⟨z,e⟩ ↦ ⟨z,(h z).symm.trans e⟩,fun ⟨z,e⟩ ↦ ⟨z,(h z).trans e⟩⟩
  let p : PrimeSpectrum B := ⟨RingHom.ker x.toRingHom,RingHom.ker_isPrime _⟩
  have : Module.Finite B (underlying ι.toRingHom X) := hf
  have hy' : Module.Finite B (underlying ι.toRingHom Y) := Module.Finite.of_surjective q hq
  have hy : finiteOver ι Y := hy'
  rw [mem_points ι hy,mem_points ι hf]
  exact special_support t q hq hk p

end BMSZ.AC.Rees

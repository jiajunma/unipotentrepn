import CombUnipotent.AC.OrbitRadical
import CombUnipotent.AC.OrbitLengthReading
import CombUnipotent.AC.OrbitSeparated

/-! # The point test and descent for finite modules with bounded support
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

universe w

variable {k B R : Type} [Field k] [IsAlgClosed k] [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [Ring R] [Algebra k R]
    (ι : B →ₐ[k] R)

variable {X Y : ModuleCat.{0} R} {Z : Set (B →ₐ[k] k)}
variable {Γ : Type} (ρ : Γ → B →ₐ[k] B) (u : Γ → Rˣ)
    (hu : ∀ g a, ι (ρ g a) = (u g : R) * ι a * (↑(u g)⁻¹ : R))

include hu in
theorem class_at_point (Z' : Set (B →ₐ[k] k)) (hZ : equations Z' ≤ equations Z)
    (x : B →ₐ[k] k) (hx : x ∈ Z') (b : B) (hb : x b ≠ 0)
    (ho : ∀ y ∈ Z', y b ≠ 0 → ∃ g, y = x.comp (ρ g))
    (hX : onSet ι Z X) (hY : onSet ι Z Y) (eq : sameClass.{w} (onSet ι Z) X Y) :
    (x ∈ points ι X ↔ x ∈ points ι Y) ∧
    (x ∉ points ι X → sameClass.{w} (complement ι x (onSet ι Z)) X Y) := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have hd := onSet_parts ι Z
  have hf : ∀ M, onSet ι Z M → finiteOver ι M := fun _ h ↦ h.1
  obtain ⟨P,_,_,hl⟩ := generic_length ι ρ u hu hd hf Z' x hx
    (fun _ h ↦ hZ.trans (radical_bound ι h)) b hb ho
  have hv : vanishes (denominators ι x) X ↔ vanishes (denominators ι x) Y := by
    have e : complement ι x (onSet ι Z) X ↔ complement ι x (onSet ι Z) Y := by
      rw [(hl X hX).1, (hl Y hY).1, same_length ι P hl eq]
    simpa only [complement, and_iff_right hX, and_iff_right hY] using e
  refine ⟨not_congr hv, fun hn ↦ ?_⟩
  have ha : vanishes (denominators ι x) X := not_not.mp hn
  exact remove_point_orbit ι x hd hf (onSet_product ι Z) (onSet_zero ι Z) hl
    ⟨hX,ha⟩ ⟨hY,hv.mp ha⟩ eq

end BMSZ.AC.Orbit

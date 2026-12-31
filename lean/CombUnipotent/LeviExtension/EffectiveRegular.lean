import CombUnipotent.LeviExtension.EffectiveTarget

/-! # Adjoining regular functions to the symbol entries -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct


def promote (G S : Type) [CommRing S] [Algebra ℂ S] : (G → ℂ) →ₐ[ℂ] (G → S) where
  toFun f k := algebraMap ℂ S (f k)
  map_zero' := funext fun _ ↦ map_zero _
  map_one' := funext fun _ ↦ map_one _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _
  commutes' _ := rfl

variable {G S : Type} [CommRing S] [Algebra ℂ S] (A : Subalgebra ℂ (G → ℂ))
  (T : Subalgebra ℂ (G → S))

def combined : Subalgebra ℂ (G → S) := A.map (promote G S) ⊔ T

theorem regular_mem {b : G → ℂ} (hb : b ∈ A) : promote G S b ∈ combined A T :=
  (le_sup_left : A.map (promote G S) ≤ combined A T) (Subalgebra.mem_map.mpr ⟨b,hb,rfl⟩)

theorem target_le : T ≤ combined A T := le_sup_right

theorem combined_noetherian (ha : Algebra.FiniteType ℂ A) (ht : Algebra.FiniteType ℂ T) :
    IsNoetherianRing (combined A T) := by
  have : Algebra.FiniteType ℂ (combined A T) := (Subalgebra.fg_iff_finiteType _).mp
    ((((Subalgebra.fg_iff_finiteType A).mpr ha).map (promote G S)).sup
      ((Subalgebra.fg_iff_finiteType T).mpr ht))
  exact Algebra.FiniteType.isNoetherianRing ℂ _

theorem combined_induction {p : (G → S) → Prop} {b : G → S} (h : b ∈ combined A T)
    (ha : ∀ a ∈ A, p (promote G S a)) (ht : ∀ t ∈ T, p t)
    (hadd : ∀ x y, p x → p y → p (x+y)) (hmul : ∀ x y, p x → p y → p (x*y)) : p b := by
  rw [combined,← Algebra.adjoin_eq (A.map (promote G S)),← Algebra.adjoin_eq T,
    ← Algebra.adjoin_union] at h
  refine Algebra.adjoin_induction (motive := fun x _ ↦ p x) ?_
    (fun r ↦ ht _ (T.algebraMap_mem r)) (fun x y _ _ ↦ hadd x y) (fun x y _ _ ↦ hmul x y) h
  rintro x (hx|hx)
  · obtain ⟨a,ha',rfl⟩ := Subalgebra.mem_map.mp hx
    exact ha _ ha'
  · exact ht _ hx

end BMSZ.Theory.LeviExtension.Effective

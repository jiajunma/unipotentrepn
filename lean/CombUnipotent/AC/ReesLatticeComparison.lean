import CombUnipotent.AC.ReesShiftPower
import CombUnipotent.AC.ReesClearingMap

/-! # Independence for any two lattices with the same saturation
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Orbit
open scoped Classical

universe w

variable {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    (f : End A M) (I J : Submodule A M)
    (hi : ∀ x ∈ I, f x ∈ I) (hj : ∀ x ∈ J, f x ∈ J)

/-- No finiteness is required of the ambient localized module. -/
theorem lattice_independence [IsNoetherian A I] [IsNoetherian A J]
    (hf : Function.Injective f) (h : saturation f I = saturation f J)
    {D : ModuleCat.{0} A → Prop} (hd : subquotients D)
    (ha : D (ModuleCat.of A (I ⧸ (f.restrict (p := I) hi).range)))
    (hb : D (ModuleCat.of A (J ⧸ (f.restrict (p := J) hj).range))) :
    sameClass.{w} D (ModuleCat.of A (I ⧸ (f.restrict (p := I) hi).range))
      (ModuleCat.of A (J ⧸ (f.restrict (p := J) hj).range)) := by
  have hIJ : I ≤ saturation f J := by
    rw [← h]
    intro x hx
    exact (saturation_mem f I hi x).mpr ⟨0,by simpa using hx⟩
  obtain ⟨n,hn⟩ := uniform_shift f I J hj hIJ
  let u : I →ₗ[A] J :=
    ((f ^ n).comp I.subtype).codRestrict J (fun x ↦ hn _ x.prop)
  have hu (x : I) : u (f.restrict hi x) = f.restrict hj (u x) := by
    apply Subtype.ext
    exact DFunLike.congr_fun (Commute.pow_left (Commute.refl f) n).eq x.val
  have hinj (k : ℕ) : Function.Injective (f ^ k : End A M) := by
    induction k with
    | zero => rw [pow_zero]; exact Function.injective_id
    | succ k ih => rw [pow_succ']; exact hf.comp ih
  apply clearing_class (f.restrict hi) (f.restrict hj) u hu _ _ _ hd ha hb
  · intro x y e
    exact Subtype.ext (hinj n (congrArg Subtype.val e))
  · intro x y e
    exact Subtype.ext (hf (congrArg Subtype.val e))
  · intro y
    have hy : y.val ∈ saturation f I := by
      rw [h]
      exact (saturation_mem f J hj _).mpr ⟨0,by simpa using y.prop⟩
    obtain ⟨m,hm⟩ := (saturation_mem f I hi _).mp hy
    refine ⟨n+m,⟨(f ^ m) y.val,hm⟩,Subtype.ext ?_⟩
    rw [restricted_power,pow_add]
    rfl

end BMSZ.AC.Rees

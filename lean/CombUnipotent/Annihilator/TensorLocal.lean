import CombUnipotent.Annihilator.TensorChange
import CombUnipotent.Annihilator.GeneralCartan

/-! # Cartan local finiteness for actual tensor products -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall TensorCoordinates
open scoped Classical

namespace Products
variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {T : Tensors Q}
  {I : Type} {A : I → Fibre D.U} (P : Products T A) (f : T.F) (i : I)
  {J : Type} [Fintype J] (e : Basis J ℂ (T.obj f).V)

theorem finite_coordinates (h : B.LocallyFinite (A i))
    (x : J → (A i).V) : ∃ W : Submodule ℂ (A i).V, FiniteDimensional ℂ W ∧
      (∀ j, x j ∈ W) ∧ B.CartanStable (A i) W := by
  choose S hfg hx hs using fun j ↦ h (x j)
  refine ⟨⨆ j, S j, Module.Finite.of_fg (Submodule.fg_iSup S hfg),
    fun j ↦ Submodule.mem_iSup_of_mem j (hx j),?_⟩
  intro H y hy
  let d := (A i).d (D.gen H.val)
  suffices le : ⨆ j, S j ≤ (⨆ j, S j).comap d from le hy
  exact iSup_le fun j v hv ↦ Submodule.mem_iSup_of_mem j (hs j ⟨H.val,B.le H.prop⟩ v hv)

include P f in
theorem cartan_finite (h : B.LocallyFinite (A i)) : B.CartanFinite (P.obj f i) := by
  intro x
  let e := P.basis f
  let t := P.tuple f i e
  obtain ⟨W,hw,hx,hs⟩ := finite_coordinates (B := B) (A := A) i h (t x)
  let S : Submodule ℂ (P.obj f i).V :=
    { carrier := {v | ∀ j, t v j ∈ W}
      zero_mem' := fun j ↦ by rw [map_zero]; exact W.zero_mem
      add_mem' := fun {u v} hu hv j ↦ by rw [map_add]; exact W.add_mem (hu j) (hv j)
      smul_mem' := fun c _ hv j ↦ by rw [map_smul]; exact W.smul_mem c (hv j) }
  refine ⟨S,?_,hx,?_⟩
  · let g : S →ₗ[ℂ] (Fin (P.n f) → W) := {
      toFun v j := ⟨t v.val j,v.prop j⟩
      map_add' := by intro v w; funext j; apply Subtype.ext; exact congrFun (map_add t v.val w.val) j
      map_smul' := by intro c v; funext j; apply Subtype.ext; exact congrFun (map_smul t c v.val) j }
    exact FiniteDimensional.of_injective g fun v w he ↦
      Subtype.ext (t.injective (funext fun j ↦ congrArg Subtype.val (congrFun he j)))
  intro H v hv j
  change P.tuple f i e ((P.obj f i).d (D.gen H.val) v) j ∈ W
  rw [P.tuple_action]
  exact W.add_mem (hs H _ (hv j)) (W.sum_mem fun k _ ↦ W.smul_mem _ (hv k))

end Products
end BMSZ.Counting.Continuation.AV

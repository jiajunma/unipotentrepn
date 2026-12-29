import CombUnipotent.AC.OrbitPointAction
import CombUnipotent.AC.OrbitPointNakayama

/-! # Nonzero fibres of modules meeting a point
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {k B R : Type} [Field k] [CommRing B] [Algebra k B] [Ring R] [Algebra k R]
    (ι : B →ₐ[k] R) (x : B →ₐ[k] k)
variable {M : Type} [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]

theorem nonzero_at (h : finiteOver ι (ModuleCat.of R M))
    (hn : ¬ vanishes (denominators ι x) (ModuleCat.of R M)) :
    Nontrivial (M ⧸ pointKernel k (denominators ι x) M) := by
  let := Module.compHom M ι.toRingHom
  let : Module.Finite B M := h
  let K := pointKernel k (denominators ι x) M
  let I := RingHom.ker x.toRingHom
  let T := I • (⊤ : Submodule B M)
  have hle (m : M) (hm : m ∈ K) : m ∈ T := by
    induction hm using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨_, ⟨b,hb,rfl⟩, z, rfl⟩ := hy
      change b • z - z ∈ T
      have hi : b - 1 ∈ I := by
        change x (b - 1) = 0
        rw [map_sub, hb, map_one, sub_self]
      simpa only [sub_smul, one_smul] using
        (Submodule.smul_mem_smul hi (show z ∈ (⊤ : Submodule B M) from Submodule.mem_top))
    | zero => exact T.zero_mem
    | add _ _ _ _ ha hb => exact T.add_mem ha hb
    | smul a y _ hy =>
      have ha := T.smul_mem (algebraMap k B a) hy
      change ι (algebraMap k B a) • y ∈ T at ha
      rwa [ι.commutes, IsScalarTower.algebraMap_smul] at ha
  by_contra! he
  have ht : (⊤ : Submodule B M) ≤ T := by
    intro m _
    exact hle m ((Submodule.Quotient.mk_eq_zero K).mp (he.elim _ _))
  obtain ⟨r,hr,hrm⟩ := point_nakayama x ht
  exact hn (fun m ↦ ⟨ι r, ⟨r,hr,rfl⟩, hrm m⟩)

end BMSZ.AC.Orbit

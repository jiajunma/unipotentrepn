import CombUnipotent.AC.TopZero

/-! # Vanishing in the full equivariant class group -/

noncomputable section
namespace BMSZ.AC.Bundles
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS Orbit.Levi
open Homogeneous hiding Poly
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : Cover G Q} {xs : DualPart}
  {M : Type} [AddCommGroup M] [Module (Poly V) M] {v : G → M →+ M}
  {N : Type} [AddCommGroup N] [Module (Poly V) N] {w : G → N →+ N}

theorem vanish_value (hv : (Mixed.classes s xs).valid v)
    (h : TopZero Q xs M) : (Mixed.classes s xs).value v = 0 := by
  let _ := Module.compHom M (algebraMap ℂ (Poly V))
  let _ := IsScalarTower.of_compHom ℂ (Poly V) M
  obtain ⟨_,⟨m,hm⟩,d,_⟩ := Mixed.domain_iff.mp hv
  rw [Mixed.layers d hv hm]
  refine Finset.sum_eq_zero fun n _ ↦ Mixed.reduced_zero _ fun i ↦ ?_
  exact h.layer (((orbitRanks_placed Q xs).index s).slice i)
    ((orbitRanks Q xs).column i i.prop) n

theorem vanish_top (hs : ClassicalCover s) (hv : (Mixed.classes s xs).valid v)
    (h : TopZero Q xs M) : cycle hs xs v = 0 := by
  rw [cycle,vanish_value hv h,map_zero]

theorem exact_top (hs : ClassicalCover s) (hv : (Mixed.classes s xs).valid v)
    (f : M →ₗ[Poly V] N) (hf : Function.Surjective f)
    (he : ∀ g x, f (v g x) = w g (f x)) (h : TopZero Q xs f.ker) :
    (Mixed.classes s xs).valid w ∧ (Mixed.classes s xs).value (onKernel f he) = 0 ∧
      cycle hs xs v = cycle hs xs w := by
  obtain ⟨hk,hw,eq⟩ := (Mixed.classes s xs).short (v := onKernel f he)
    f.ker.subtype f Subtype.val_injective hf (Submodule.range_subtype _)
    (fun _ _ ↦ rfl) he hv
  have hz := vanish_value hk h
  exact ⟨hw,hz,by rw [cycle,cycle,eq,hz,zero_add]⟩

end BMSZ.AC.Bundles

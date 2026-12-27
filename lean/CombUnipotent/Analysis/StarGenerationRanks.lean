import CombUnipotent.Analysis.IntegralGoodWeak

/-! # Invariance of the rank formula under an isomorphism of symbol modules -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open Module BMSZ.Orbit BMSZ.Orbit.SYD Moment
open scoped Classical

namespace OrbitRanks
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {xs : DualPart}
  {E F : Type*} [AddCommGroup E] [Module (Poly V) E]
  [AddCommGroup F] [Module (Poly V) F]

theorem power_map (e : E ≃ₗ[Poly V] F) (I : Ideal (Poly V)) (n : ℕ) :
    (power E I n).map e.toLinearMap = power F I n := by
  rw [power,power,Submodule.map_smul'',Submodule.map_top,LinearMap.range_eq_top.mpr e.surjective]

def modEquiv (e : E ≃ₗ[Poly V] F) (I : Ideal (Poly V)) :
    (E ⧸ multiple E I) ≃ₗ[Poly V] (F ⧸ multiple F I) := by
  refine Submodule.Quotient.equiv _ _ e ?_
  rw [multiple,multiple,Submodule.map_smul'',Submodule.map_top,
    LinearMap.range_eq_top.mpr e.surjective]

def layersEquiv (e : E ≃ₗ[Poly V] F) (I : Ideal (Poly V)) (n : ℕ) :
    Layer E I n ≃ₗ[Poly V] Layer F I n :=
  modEquiv (e.ofSubmodules _ _ (power_map e I n)) I

variable [Module ℂ E] [IsScalarTower ℂ (Poly V) E]
  [Module ℂ F] [IsScalarTower ℂ (Poly V) F]
  {O : OrbitRanks V xs} {a : SYD.Cycle}

theorem weak_eq (O : OrbitRanks V xs) (e : E ≃ₗ[Poly V] F) (n : ℕ) :
    O.weak E n = O.weak F n := by
  unfold weak
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (Finsupp.single j) ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  apply congrArg (fun z : ℕ ↦ (z : ℤ))
  exact ((modEquiv (layersEquiv e O.ideal k) (point (O.matrix j)).asIdeal).restrictScalars ℂ).finrank_eq

theorem reads_transport (e : E ≃ₗ[Poly V] F) (h : O.reads E a) : O.reads F a := by
  obtain ⟨n,hz,hf,rfl⟩ := h
  refine ⟨n,?_,fun k hk ↦ ?_,O.weak_eq e n⟩
  · rw [← power_map e,hz,Submodule.map_bot]
  · have := hf k hk
    exact Module.Finite.of_surjective _ (layersEquiv e O.ideal k).surjective

end OrbitRanks

namespace Moment.Layers
variable {V X Y : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {F : Layers V X} {p : X →ₗ[ℂ] Y} {b : Coordinate V → Module.End ℂ Y}

theorem injective_image (h : ∀ a x, p (F.act a x) = b a (p x))
    (hp : Function.Injective p) :
    Function.Injective (F.maps p b h).induced := by
  apply (injective_iff_map_eq_zero _).mpr
  intro m
  obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective m
  rw [Maps.induced_mk]
  intro hz
  have hl := (Submodule.Quotient.mk_eq_zero _).mp hz
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  intro n
  obtain ⟨x,hx,he⟩ := hl n
  exact (hp (show p x = p (z.val (n+1)) from he)) ▸ hx

end Moment.Layers

end BMSZ.Analysis.SectionTen

import CombUnipotent.Analysis.IntegralFockReflectionPhase
import CombUnipotent.Analysis.IntegralFockCover

/-! # Deformation to the compact subgroup and scalar correction by reality -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open Heisenberg RootDensity Symplectic

variable {G K : Type*} [Group G] [Group K] [TopologicalSpace G] [TopologicalSpace K]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {M : C.MatrixModel K} {a : Signature}
  (X : Extension G M a) [IsTopologicalGroup K] [IsTopologicalGroup G] [T2Space G]

theorem to_compact (hf : (X.cover.proj.ker : Set G).Finite) (g : G) :
    ∃ p : ℝ → G, Continuous p ∧ p 1 = g ∧ p 0 ∈ Kernel.compact X.defining.data.rep := by
  obtain ⟨k,b,hg,h₀,_,_,hc⟩ := M.radial (X.cover.proj g)
  let f : C(ℝ,K) := ⟨fun t ↦ (k : K)*b t,continuous_const.mul hc⟩
  obtain ⟨p,⟨h₁,he⟩,_⟩ := (X.cover.covering hf).existsUnique_continuousMap_lifts f 1 g hg
  refine ⟨p,p.continuous,h₁,?_⟩
  have e : X.cover.proj (p 0) = (k : K) * b 0 := congrFun he 0
  rw [h₀,mul_one] at e
  change (M.rep (X.cover.proj (p 0))).val ∈ C.compactGroup
  rw [e]
  exact k.property

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension

namespace BMSZ.Analysis.Symplectic.SignedIsometry
open Heisenberg

variable {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] {l : ℕ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}

theorem trivial_split (A : SignedIsometry C (-1)) (F : Adapted C l)
    (P : Canonical.Action G l) (f : G → C.realGroup)
    (hc : ∀ g x, A.e ((f g).val x) = (f g).val (A.e x))
    (hm : ∀ g x z, (P.lift g).sym (point x z) = point (F.act (f g) x) z)
    (hd : ∀ g : G, ∃ p : ℝ → G, Continuous p ∧ p 1 = g ∧ (P.lift (p 0)).UnitaryFrame) :
    ∃ u : P.Split, ∀ g, u.z g = 1 := by
  obtain ⟨R,hR,hr⟩ := A.phase_operator F
  have h : P.Reality := {
    R := R, unitary := hR, deform := hd
    commute := by
      intro g y
      obtain ⟨x,z,rfl⟩ := point_surj y
      rw [← P.sym,← P.sym,hm,hr,hr,hm,A.commutes _ _ (hc g)] }
  refine ⟨⟨fun _ ↦ 1,continuous_const,?_⟩,fun _ ↦ rfl⟩
  intro g b
  rw [one_mul,one_mul]
  apply P.phase_unique (g*b)
  intro v
  rw [Circle.coe_one,one_smul,← P.phase_spec,Canonical.Action.lift_mul h]

end BMSZ.Analysis.Symplectic.SignedIsometry

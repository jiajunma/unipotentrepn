import CombUnipotent.Homogeneous.ExpressionBridge
import CombUnipotent.AC.JointRing
import CombUnipotent.AC.Descended

/-! # Polynomiality of the descended representation on both sheets -/

noncomputable section
namespace BMSZ.AC.Joint
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  {xs ys : DualPart}

variable {i : (orbitRanks Q ys).points} {j : (orbitRanks P xs).points}
  {f f' f'' : W →ₗ[ℂ] V} {g g' : At s i} {k k' : H}
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {ρ : At s i →* Module.End ℂ X} {σ : At s i →* Module.End ℂ Y}

open Homogeneous

theorem action_coeff (hs : ClassicalCover s) (ht : ClassicalCover t)
    (hf : f ∈ incident P Q i j) (hp : Partners s t i j f)
    (hr : Stabilizer.Polynomial (Stabilizer.groupAt s (orbitRanks Q ys))
      (Stabilizer.coordinates s) ρ)
    (x : Space ρ f) (ℓ : Dual ℂ (Space ρ f)) :
    (fun k ↦ ℓ (action ρ hp k x)) ∈
      symbols (fun k : At t j ↦ Stabilizer.coordinates t k.val) := by
  obtain ⟨x,rfl⟩ := (diffs s (s.stabilizer f) ρ).mkQ_surjective x
  obtain ⟨a,ha,he⟩ := twist_mem hr x (ℓ.comp (quot ρ f))
  rw [CoverRing.all_coordinates] at ha
  apply descend_snd hs ht hf hp
  have eq (u : joint s t f) :
      ℓ (action ρ hp (snd s t hf u) (quot ρ f x)) = t.vacuum u.val.2 * a u.val.1 := by
    have h : s.Matches t f u.val.1 u.val.2 := u.prop
    let g : At s i := ⟨_,source_mem hf h⟩
    change ℓ (action ρ hp (snd s t hf u) (quot ρ f x)) =
      t.vacuum (snd s t hf u).val * a g.val
    rw [action_apply ρ hp _ g h,he g,LinearMap.comp_apply,map_smul (quot ρ f),
      ← smul_smul,map_smul ℓ,smul_eq_mul]
  simp_rw [eq]
  exact Subalgebra.mul_mem _ (snd_regular s t f (vacuum_mem t)) (fst_regular s t f ha)

/-- Use the original vacuum in the action and the dual vacuum in the
coordinate system. The change of coordinates swaps two scalar symbols. -/
theorem action_regular [FiniteDimensional ℂ X] (hs : ClassicalCover s) (ht : ClassicalCover t)
    (hf : f ∈ incident P Q i j) (hp : Partners s t i j f)
    (hr : Stabilizer.Polynomial (Stabilizer.groupAt s (orbitRanks Q ys))
      (Stabilizer.coordinates s) ρ) :
    Stabilizer.Polynomial (Stabilizer.groupAt (dualCover t) (orbitRanks P xs))
      (Stabilizer.coordinates (dualCover t)) (action (t := t) ρ hp) := by
  intro x
  obtain ⟨a,ha,he⟩ := PolynomialVector.expression
    (r := fun k : At t j ↦ Stabilizer.coordinates t k.val) (v := fun k ↦ action ρ hp k x)
    (action_coeff hs ht hf hp hr x)
  let e := Sum.map (id : Coordinate W → Coordinate W) Bool.not
  refine ⟨_,Stabilizer.pull e ha,fun k ↦ ?_⟩
  have h : Stabilizer.coordinates (dualCover t) k.val ∘ e =
      Stabilizer.coordinates t k.val := by
    funext i
    rcases i with i|(_|_)
    · rfl
    · rfl
    change t.vacuum (k.val⁻¹)⁻¹ = t.vacuum k.val
    rw [inv_inv]
  rw [h]
  exact he k

end BMSZ.AC.Joint

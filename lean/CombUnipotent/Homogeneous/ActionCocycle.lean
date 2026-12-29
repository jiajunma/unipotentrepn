import CombUnipotent.Homogeneous.ExpressionBridge
import CombUnipotent.Homogeneous.InducedAction

/-! # Polynomial extension of a stabilizer matrix on the fibre product -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {G : Type} [Group G] {U : Subgroup G} {B : CoordAlg ℂ G}
  {C : CoordAlg ℂ (G ⧸ U)} {n m k : ℕ}

variable {ι : Type} {r : G → ι → ℂ} {ρ : U →* Module.End ℂ (Vec n)}

/-- Only the entries are extended. The multiplication law is required
on the full stabilizer, where the extension agrees with the action. -/
theorem extend_stabilizer (h : PolynomialAction (symbols (fun u : U ↦ r u.val)) ρ) :
    ∃ F : G → Matrix (Fin n) (Fin n) ℂ, (∀ i j, (fun g ↦ F g i j) ∈ symbols r) ∧
      ∀ u : U, F u.val = LinearMap.toMatrix' (ρ u) := by
  have hh (i j : Fin n) :
      (fun u : U ↦ LinearMap.toMatrix' (ρ u) i j) ∈ symbols (fun u : U ↦ r u.val) :=
    h (Pi.single j 1) (LinearMap.proj i)
  choose a ha using fun i j ↦ restrict_surjective r (fun u : U ↦ u.val) ⟨_,hh i j⟩
  refine ⟨fun g ↦ Matrix.of (fun i j ↦ (a i j).val g),fun i j ↦ (a i j).property,?_⟩
  intro u
  exact Matrix.ext fun i j ↦ congrFun (congrArg Subtype.val (ha i j)) u

theorem action_cocycle (b : GroupCoords (symbols r))
    (h : PolynomialAction (symbols (fun u : U ↦ r u.val)) ρ) :
    ∃ D : G → G → Matrix (Fin n) (Fin n) ℂ, CosetCocycle U (symbols r) D ∧
      ∀ x (u : U), D x (x*u.val) = LinearMap.toMatrix' (ρ u) := by
  obtain ⟨F,hF,hr⟩ := extend_stabilizer h
  refine ⟨fun x y ↦ F (x⁻¹*y),⟨fun i j ↦ b.quotient (hF i j),?_,?_⟩,?_⟩
  · intro x
    simpa using hr (1 : U)
  · intro x y z hxy hyz
    let u : U := ⟨x⁻¹*y,hxy⟩
    let v : U := ⟨y⁻¹*z,hyz⟩
    have he : x⁻¹*z = (u*v).val := by simp [u,v,mul_assoc]
    change F u.val * F v.val = _
    rw [he,hr,hr,hr,map_mul,LinearMap.toMatrix'_mul]
  · intro x u
    simpa only [inv_mul_cancel_left] using hr u

end BMSZ.Homogeneous

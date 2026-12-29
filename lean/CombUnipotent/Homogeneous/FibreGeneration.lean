import CombUnipotent.Homogeneous.ColumnCombination

/-! # Generating the translated subspace at a point of the orbit -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K X Y Z : Type*} [Field K]
variable {G H : Type*} [Group G] [Group H] {B : CoordAlg K G} {C : CoordAlg K H}
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {U : Subgroup G} {ρ : G →* Module.End K V} {P : Submodule K V}
variable {A : CoordAlg K G} [CharZero K] [IsAlgClosed K] [FiniteDimensional K V]

/-- Polynomial sections in the translates of P take all possible
values at a common point. -/
theorem Stable.generation (hP : Stable U ρ P)
    (q : OrbitAlgebra U A B) (hρ : PolynomialAction B ρ) :
    ∃ g : G, ∀ w ∈ P, ∃ s : G → V, PolynomialVector A s ∧
      (∀ x, ∃ v ∈ P, s x = ρ x v) ∧ s g = ρ g w := by
  obtain ⟨n,i,r,hi,hr⟩ := subspace_coordinates P
  obtain ⟨p,hp⟩ := has_component A
  obtain ⟨a,ha,M,he,hd⟩ := hP.frame i r hi hr q hρ p hp
  obtain ⟨b,hb,g,hbg,hag⟩ := q.vector_multiplier p hp ha
    (movedColumn i ρ B M) (movedColumn_poly i hρ M) he
  refine ⟨g,fun w hw ↦ ?_⟩
  have hbw : (b.val g)⁻¹ • w ∈ LinearMap.range i := by
    rw [hi]
    exact P.smul_mem _ hw
  obtain ⟨v,hv⟩ := hbw
  obtain ⟨c,hc⟩ := column_surjective (hd _ hag) v
  let s := fun x ↦ b.val x • ρ x (i ((M.map (evalAt B x)).mulVec c))
  refine ⟨s,?_,?_,?_⟩
  · have hh := polynomial_combination (fun j x ↦ b.val x • movedColumn i ρ B M j x) c hb
    have e : s = (fun x ↦ ∑ j, c j • (b.val x • movedColumn i ρ B M j x)) :=
      funext fun x ↦ moved_sum i M c x _
    rw [e]
    exact hh
  · intro x
    let v := (M.map (evalAt B x)).mulVec c
    have hm : i v ∈ P := hi ▸ LinearMap.mem_range_self i v
    exact ⟨b.val x • i v,P.smul_mem _ hm,(map_smul (ρ x) _ _).symm⟩
  · unfold s
    rw [hc,hv,map_smul,smul_inv_smul₀ hbg]

/-- Translate the common point to a chosen lift. -/
theorem Stable.prescribe (hP : Stable U ρ P) (q : OrbitAlgebra U A B)
    (hρ : PolynomialAction B ρ) (g : G) {w : V} (hw : w ∈ P) :
    ∃ s : G → V, PolynomialVector A s ∧
      (∀ x, ∃ v ∈ P, s x = ρ x v) ∧ s g = ρ g w := by
  obtain ⟨y,hy⟩ := hP.generation q hρ
  obtain ⟨s,hs,he,hw'⟩ := hy w hw
  let t := y * g⁻¹
  have ht : t * g = y := inv_mul_cancel_right _ _
  refine ⟨fun x ↦ ρ t⁻¹ (s (t*x)),(hs.pull (q.left t)).linear _,?_,?_⟩
  · intro x
    obtain ⟨v,hv,hx⟩ := he (t*x)
    refine ⟨v,hv,?_⟩
    dsimp only
    rw [hx,← mul_apply_eq_comp,← map_mul,inv_mul_cancel_left]
  · dsimp only
    rw [ht,hw',← mul_apply_eq_comp,← map_mul,show t⁻¹ * y = g by rw [← ht,inv_mul_cancel_left]]

end BMSZ.Homogeneous

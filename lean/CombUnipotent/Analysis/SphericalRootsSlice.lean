import CombUnipotent.Analysis.SphericalRootsFactor

/-! # Rank-one row normalization and the resulting simple intertwining step -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real MeasureTheory Filter Topology

variable {R : Signature} {n : ℕ} {o : Order R n}
    {G : Type*} [Group G] [TopologicalSpace G] {B K : Subgroup G}
    {C : Triangular.Chart B (w o)}

/-- A normalized rank-one row. The real squared norm on this coordinate
slice has weights 1,2,1,1. The ambient space may be larger than the slice.
Only the restriction to the rank-one subgroup is used. -/
structure Slice (F : Factor C K) where
  rankOne : Subgroup G
  X : Type
  lengthSq : X → ℝ
  row : ℝ → Coord F.root.m → Coord F.root.n → ℝ → X
  metric : ∀ a x y d, lengthSq (row a x y d) =
    a^2 + 2*(∑ i, x i ^ 2) + (∑ i, y i ^ 2) + d^2
  base : X
  act : rankOne →* Function.End X
  iso : ∀ k : rankOne, k.val ∈ K → ∀ x, lengthSq (act k x) = lengthSq x
  scale : ∀ b : rankOne, ∀ p : B, b.val = p.val →
    act b⁻¹ base = row 0 0 0 (exp (-F.root.α (C.H p)))
  axis : ∀ b : B, b.val ∈ rankOne → ∃ t : ℝ, C.H b = t • F.root.v
  decomp : ∀ x, ∃ (b : B) (k : K), b.val ∈ rankOne ∧ k.val ∈ rankOne ∧
    (F.w : G) * F.u x = (b : G) * k
  action : ∀ x, ∀ g : rankOne, g.val = (F.w : G) * F.u x →
    act g⁻¹ base = row 1 x.1 x.2 (∑ i, x.1 i ^ 2)

namespace Slice
variable {F : Factor C K} (S : Slice F) (D : ANCoordinates B K)

include S in
theorem read_height (x : Shell.Space F.root.m F.root.n) :
    C.H (D.β ((F.w : G)*F.u x)) = -Shell.height x • F.root.v := by
  obtain ⟨b,k,hb,hk,he⟩ := S.decomp x
  let b' : S.rankOne := ⟨b,hb⟩
  let k' : S.rankOne := ⟨k,hk⟩
  obtain ⟨t,ht⟩ := S.axis b hb
  have h₁ : S.lengthSq (S.act (b'*k')⁻¹ S.base) = Shell.size x := by
    rw [S.action x _ he.symm,S.metric,Shell.size]
    ring
  have h₂ : S.lengthSq (S.act (b'*k')⁻¹ S.base) = exp (2*(-t)) ^ 2 := by
    rw [mul_inv_rev,map_mul]
    change S.lengthSq (S.act k'⁻¹ (S.act b'⁻¹ S.base)) = _
    rw [S.iso k'⁻¹ (K.inv_mem k.property),
      S.scale b' b rfl,S.metric,ht,map_smul,F.root.coroot,smul_eq_mul]
    simp only [Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,mul_zero,zero_add]
    rw [show -(t*2) = 2*(-t) by ring]
  have h₃ := h₂.symm.trans (h₁.trans (Shell.two_height x).symm)
  have ht' : t = -Shell.height x := by
    have hh := exp_injective ((sq_eq_sq₀ (exp_pos _).le (exp_pos _).le).mp h₃)
    linarith
  rw [he,D.read_β,ht,ht']

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
  [SecondCountableTopology G] [LocallyCompactSpace B]

def step : Bruhat.Root (seed o D C) where
  m := F.root.m
  n := F.root.n
  v := F.root.v
  α := F.root.α
  coroot := F.root.coroot
  half := F.root.half_coroot
  w := F.w
  u := F.u
  cont := F.cont
  height := S.read_height D
  shift b := F.translate (F.motion b).choose
  preserves _ := F.translate_volume _
  move b x := by
    obtain ⟨q,hq,he⟩ := (F.motion b).choose_spec x
    exact ⟨q,he,hq⟩

end Slice
end BMSZ.Analysis.Positive.ClassicalRoots

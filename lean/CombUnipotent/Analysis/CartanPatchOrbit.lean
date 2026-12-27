import CombUnipotent.Analysis.CartanPatchAverage

/-!
# A compact angular action and a single transverse patch

Injectivity and openness are tested at one regular parameter. The
angular parameters need not cover a fundamental domain or be unique
against their boundary.
-/

noncomputable section
namespace BMSZ.Analysis.Polar.Seed

open RootDensity Real ClassicalSpace Set MeasureTheory
open scoped ENNReal

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature} {H : Seed C R}
  {G : Type*} [Group G] [TopologicalSpace G] {M : C.MatrixModel G}
  [IsTopologicalGroup G] [T2Space G] {X : Type*} [TopologicalSpace X]

/-- Use a right action so that its averaging measure needs only left invariance. -/
def turn (M : C.MatrixModel G) (k : M.compact × M.compact) (g : G) :=
  ((k.1⁻¹ : M.compact) : G) * g * k.2

omit [FiniteDimensional ℂ V] [IsTopologicalGroup G] [T2Space G] in
theorem turn_mul (k l : M.compact × M.compact) (g : G) :
    turn M k (turn M l g) = turn M (l * k) g := by simp [turn,mul_assoc]

omit [FiniteDimensional ℂ V] [T2Space G] in
theorem turn_cont (M : C.MatrixModel G) : Continuous (Function.uncurry (turn M)) := by
  unfold Function.uncurry turn
  fun_prop

omit [IsTopologicalGroup G] [T2Space G] in
theorem coord_turn (hf : R.Fits C) (k : M.compact × M.compact) (g : G) :
    M.coord R hf (turn M k g) = M.coord R hf g :=
  M.coord_compact R hf k.1⁻¹ k.2 g

omit [FiniteDimensional ℂ V] [IsTopologicalGroup G] [T2Space G] in
theorem same_turn {l r : M.compact × M.compact} (u : Coord R.rank) (hr : u ∉ walls R)
    (he : turn M l (H.radial M u) = turn M r (H.radial M u)) :
    ∀ v, turn M l (H.radial M v) = turn M r (H.radial M v) :=
  H.same_orbit M u hr he

/-- A transverse section of one regular orbit. -/
structure Patch (H : Seed C R) (M : C.MatrixModel G) (X : Type*) [TopologicalSpace X] where
  U : Set X
  op : IsOpen U
  ne : U.Nonempty
  compact : IsCompact (closure U)
  p : X → M.compact × M.compact
  cont : ContinuousOn p U
  v : Coord R.rank
  regular : v ∈ ordered R \ walls R
  unique : InjOn (fun x ↦ turn M (p x) (H.radial M v)) U
  opened : ∀ W ⊆ U, IsOpen W → IsOpen {k | ∃ u ∈ W,
    turn M (p u) (H.radial M v) = turn M k (H.radial M v)}

namespace Patch
variable (A : Patch H M X)

def param (x : X × Coord R.rank) := turn M (A.p x.1) (H.radial M x.2)

def domain := A.U ×ˢ (ordered R \ walls R)

def singular := A.U ×ˢ (ordered R ∩ walls R)

def saturation (W : Set X) :=
  {k | ∃ u ∈ W, turn M (A.p u) (H.radial M A.v) = turn M k (H.radial M A.v)}

omit [IsTopologicalGroup G] [T2Space G] in
theorem coord (hf : R.Fits C) {x : X × Coord R.rank} (hx : x.2 ∈ ordered R) :
    M.coord R hf (A.param x) = x.2 := by
  rw [param,coord_turn hf,H.coord M hf hx.1 hx.2]

omit [IsTopologicalGroup G] [T2Space G] in
theorem inj (hf : R.Fits C) : InjOn A.param A.domain := by
  intro x hx y hy he
  have hv : x.2 = y.2 := by rw [← A.coord hf hx.2.1,he,A.coord hf hy.2.1]
  refine Prod.ext (A.unique hx.1 hy.1 ?_) hv
  unfold param at he
  rw [← hv] at he
  exact same_turn x.2 hx.2.2 he A.v

omit [IsTopologicalGroup G] [T2Space G] in
theorem rectangle (hf : R.Fits C) (W : Set X) {T : Set (Coord R.rank)}
    (ht : T ⊆ ordered R \ walls R) (k : M.compact × M.compact)
    {v : Coord R.rank} (hv : v ∈ ordered R) :
    turn M k (H.radial M v) ∈ A.param '' (W ×ˢ T) ↔ k ∈ A.saturation W ∧ v ∈ T := by
  constructor
  · rintro ⟨⟨u,t⟩,⟨hu,ht'⟩,he⟩
    have h : t = v := by
      rw [show t = M.coord R hf (A.param (u,t)) from (A.coord hf (ht ht').1).symm,
        he,coord_turn hf,H.coord M hf hv.1 hv.2]
    subst t
    exact ⟨⟨u,hu,same_turn v (ht ht').2 he A.v⟩,ht'⟩
  · rintro ⟨⟨u,hu,he⟩,ht'⟩
    exact ⟨(u,v),⟨hu,ht'⟩,same_turn A.v A.regular.2 he v⟩

omit [FiniteDimensional ℂ V] [IsTopologicalGroup G] [T2Space G] in
theorem lift_wall (k : M.compact × M.compact) (hk : k ∈ A.saturation A.U)
    {v : Coord R.rank} (hv : v ∈ ordered R) :
    turn M k (H.radial M v) ∈ A.param '' A.domain ∪ A.param '' A.singular := by
  obtain ⟨u,hu,he⟩ := hk
  by_cases h : v ∈ walls R
  · exact .inr ⟨(u,v),⟨hu,hv,h⟩,same_turn A.v A.regular.2 he v⟩
  · exact .inl ⟨(u,v),⟨hu,hv,h⟩,same_turn A.v A.regular.2 he v⟩

end Patch
end BMSZ.Analysis.Polar.Seed

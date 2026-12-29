import CombUnipotent.Homogeneous.RegularQuotient
import CombUnipotent.Homogeneous.GlobalPolynomial
import CombUnipotent.Homogeneous.ClosedStabilizer

/-! # Polynomial descent through a surjective group homomorphism

The coordinate rings consist of functions on the specified groups. The
regular quotient theorem supplies a local denominator at every point.
Surjectivity ensures that all characters of the pullback ring are realized.
-/

noncomputable section
namespace BMSZ.AC.Joint
open Homogeneous
open scoped Classical

variable {K G H ι κ : Type*} [Field K] [Group G] [Group H]
  {R : CoordAlg K G} {r : H → ι → K}

theorem projection (hr : GroupCoords R) (hs : GroupCoords (symbols r)) (π : G →* H)
    (hπ : RegularPull R (symbols r) π) :
    OrbitAlgebra π.ker (symbols (fun g ↦ r (π g))) R := by
  let j := (restrict_regular r π).toAlgHom
  refine ⟨hr,symbols_le (fun i ↦ hπ (symbol_mem r i)),?_,?_⟩
  · intro g h
    rw [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one]
    constructor
    · exact fun e ↦ hs.separates <| AlgHom.ext fun a ↦ DFunLike.congr_fun e (j a)
    intro e
    apply AlgHom.ext
    intro a
    obtain ⟨u,rfl⟩ := restrict_surjective r π a
    exact congrArg u.val e
  intro g
  apply RegularPull.symbols_of
  intro i
  simp only [map_mul]
  exact restrict_regular r π (hs.left (π g) (symbol_mem r i))

/-- To test a scalar coefficient one can pull back along the projection.
This statement includes disconnected groups and nontrivial kernels. -/
theorem descend [CharZero K] [IsAlgClosed K] (hr : GroupCoords R)
    (hs : GroupCoords (symbols r)) (π : G →* H)
    (hπ : RegularPull R (symbols r) π) (ho : Function.Surjective π)
    {f : H → K} (hf : (fun g ↦ f (π g)) ∈ R) : f ∈ symbols r := by
  have := hs.finite
  have := Algebra.FiniteType.of_surjective _ (restrict_surjective r π)
  have hp := hs.points.restrict (p := π) (fun x _ ↦ ho x)
  have hc : OnCosets π.ker (fun g ↦ f (π g)) := by
    intro g u
    change f (π (g*u.val)) = f (π g)
    rw [map_mul,MonoidHom.mem_ker.mp u.prop,mul_one]
  have hh : (fun g ↦ f (π g)) ∈ symbols (fun g ↦ r (π g)) :=
    polynomial_of_regular hp fun g ↦
      (regular_quotient (projection hr hs π hπ) hc g).mpr (RegAt.polynomial hf g)
  obtain ⟨p,he⟩ := symbols_iff.mp hh
  refine symbols_iff.mpr ⟨p,fun y ↦ ?_⟩
  obtain ⟨g,rfl⟩ := ho y
  exact he g

def combined (u : G → ι → K) (v : H → κ → K) (x : G × H) : ι ⊕ κ → K :=
  Sum.elim (u x.1) (v x.2)

omit [Group G] [Group H] in
theorem combined_eq (u : G → ι → K) (v : H → κ → K) :
    symbols (combined u v) = productRing (symbols u) (symbols v) := by
  apply le_antisymm
  · apply symbols_le
    rintro (i|i)
    · exact RegularPull.fst _ _ (symbol_mem u i)
    exact RegularPull.snd _ _ (symbol_mem v i)
  have h : RegularPull (symbols (combined u v)) (symbols u) Prod.fst :=
    RegularPull.symbols_of (fun i ↦ symbol_mem _ (Sum.inl i))
  have k : RegularPull (symbols (combined u v)) (symbols v) Prod.snd :=
    RegularPull.symbols_of (fun i ↦ symbol_mem _ (Sum.inr i))
  exact fun _ hf ↦ h.pair k hf

end BMSZ.AC.Joint

import CombUnipotent.Fock.Root

/-! # Differentiate a continuous invariant pairing in Hausdorff vector spaces -/

noncomputable section

namespace BMSZ.UnitaryFock
open Module LinearMap Finset

open BMSZ.Theory Filter Topology

variable {G H K : Type} [Group G] [Group H] [Group K]
  {X : Action (G × H)} {Y : Action (H × K)}
  {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [T2Space V]

/-- This version also works for spaces of smooth vectors with their
Fréchet topology. No choice of a norm on the target is needed. -/
def Tangent {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (g : ℝ → E) (x v : E) : Prop :=
  Tendsto g (𝓝[≠] 0) (𝓝 x) ∧
    Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ • (g t - x)) (𝓝[≠] 0) (𝓝 v)

def Invariant (X : Action (G × H)) (Y : Action (H × K))
    (f : X.V →ₗ[ℂ] Y.V →ₗ[ℂ] V) : Prop :=
  ∀ h x y, f (X.act (1,h) x) (Y.act (h,1) y) = f x y

theorem differentiate {f : X.V →ₗ[ℂ] Y.V →ₗ[ℂ] V}
    (hc : Continuous fun p : X.V × Y.V ↦ f p.1 p.2)
    (hf : Invariant X Y f) (γ : ℝ → H) {x x' : X.V} {y y' : Y.V}
    (hx : Tangent (fun t ↦ X.act (1,γ t) x) x x')
    (hy : Tangent (fun t ↦ Y.act (γ t,1) y) y y') :
    f x' y + f x y' = 0 := by
  have ht := ((hc.tendsto (x',y)).comp (hx.2.prodMk_nhds hy.1)).add
    ((hc.tendsto (x,y')).comp (tendsto_const_nhds.prodMk_nhds hy.2))
  apply tendsto_nhds_unique ht
  convert (tendsto_const_nhds (x := (0 : V)) (f := 𝓝[≠] (0 : ℝ))) using 1
  funext t
  simp only [Function.comp_apply,map_smul,LinearMap.smul_apply,
    map_sub,LinearMap.sub_apply,hf (γ t) x y,← smul_add,sub_add_sub_cancel,sub_self,smul_zero]

abbrev Outer := Poly (Fin 2) Unit
abbrev Inner := Poly Unit Empty

/-- The complexified action on the two sets of polynomial vectors.
The same real curve in the middle group must work for both actions. -/
def derived (X : Action (G × H)) (Y : Action (H × K))
    (η : Outer →ₗ[ℂ] X.V) (ζ : Inner →ₗ[ℂ] Y.V) :
    Submodule ℂ (Module.End ℂ Outer × Module.End ℂ Inner) :=
  Submodule.span ℂ {d | ∃ γ : ℝ → H,
    (∀ x, Tangent (fun t ↦ X.act (1,γ t) (η x)) (η x) (η (d.1 x))) ∧
    (∀ y, Tangent (fun t ↦ Y.act (γ t,1) (ζ y)) (ζ y) (ζ (d.2 y)))}

theorem diagonal_of_mem {f : X.V →ₗ[ℂ] Y.V →ₗ[ℂ] V}
    (hc : Continuous fun p : X.V × Y.V ↦ f p.1 p.2)
    (hf : Invariant X Y f) {η : Outer →ₗ[ℂ] X.V} {ζ : Inner →ₗ[ℂ] Y.V}
    {d : Module.End ℂ Outer × Module.End ℂ Inner} (hd : d ∈ derived X Y η ζ) :
    Diagonal ((f.comp η).compl₂ ζ) d.1 d.2 := by
  intro x y
  change f (η (d.1 x)) (ζ y) + f (η x) (ζ (d.2 y)) = 0
  induction hd using Submodule.span_induction with
  | mem d h =>
    obtain ⟨γ,hx,hy⟩ := h
    exact differentiate hc hf γ (hx x) (hy y)
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [Prod.fst_add,Prod.snd_add,LinearMap.add_apply,map_add]
    rw [add_add_add_comm,ha,hb,add_zero]
  | smul a d _ h =>
    simp only [Prod.smul_fst,Prod.smul_snd,LinearMap.smul_apply,map_smul,← smul_add,h,smul_zero]

end BMSZ.UnitaryFock

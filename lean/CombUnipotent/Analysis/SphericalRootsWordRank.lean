import CombUnipotent.Analysis.SphericalRootsSeparate

/-! # First-order rank of the full product from the rank of individual root subgroups -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Polar Polar.Tangent Bruhat

variable {R : Signature} {m n k l : ℕ} {o : Order R n}
  {G H B : Type*} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [NormedRing B] [NormedAlgebra ℝ B]
  {K : Subgroup H} {T : Frame R m K B}
  {L J : Subgroup G} {C : Triangular.Chart L (w o)}

def Immersed (T : Frame R m K B) (π₀ : G →* H) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (f : X → G) : Prop :=
  ∃ P : Probe T X, P.f = π₀ ∘ f ∧ Function.Injective P.D

def Letter.map (p : Letter C J) (x : Shell.Space p.factor.root.m p.factor.root.n) :=
  (p.factor.u x : G)

namespace Raw

variable (T) (π₀ : G →* H) (ps : List (Letter C J))

def path (x : Coord (dim ps)) := (weyl ps:G)⁻¹ * eval ps x

theorem conjugate (t : Coord R.rank) (x : Coord (dim ps)) :
    (axis C t)⁻¹ * path ps x * axis C t = path ps (dilate (weights ps t) x) := by
  have he := congrArg Inv.inv (weyl_action ps t)
  rw [mul_inv_rev,mul_inv_rev] at he
  rw [path,path,← mul_assoc,he,mul_assoc,mul_assoc,action,inv_mul_cancel_left]

theorem expand (p : Letter C J) (x : Coord (dim (p::ps))) :
    path (p::ps) x =
      ((weyl ps:G)⁻¹ * p.map (front (dim ps) p.factor.root.m p.factor.root.n x) * weyl ps) *
        path ps (back (dim ps) p.factor.root.m p.factor.root.n x) := by
  have he : (weyl (p::ps):G) = (p.factor.w:G) * weyl ps := by
    change (p.factor.w:G) * p.factor.u 0 * eval ps 0 = _
    rw [p.factor.zero,Subgroup.coe_one,mul_one]
    rfl
  rw [path,he,eval,path]
  simp only [mul_inv_rev,mul_assoc,inv_mul_cancel_left,mul_inv_cancel_left]
  rfl

omit [IsTopologicalGroup H] in
theorem empty : Immersed T π₀ (path ([] : List (Letter C J))) := by
  let P : Probe T (Coord (dim ([] : List (Letter C J)))) :=
    ⟨fun _ ↦ 1,continuous_const,rfl,0,hasStrictFDerivAt_const _ _⟩
  refine ⟨P,?_,fun x y _ ↦ ?_⟩
  · ext x
    simp [P,path,weyl,eval]
  funext i
  exact Fin.elim0 i

variable {T π₀}

variable [FiniteDimensional ℝ B]

theorem extend (p : Letter C J) (ha : Ascending ps)
    (hp : Immersed T π₀ p.map) (ht : Immersed T π₀ (path ps)) :
    Immersed T π₀ (path (p::ps)) := by
  obtain ⟨P,hP,hi⟩ := hp
  obtain ⟨Q,hQ,hj⟩ := ht
  let u := (π₀ (weyl ps))⁻¹
  let f := front (dim ps) p.factor.root.m p.factor.root.n
  let b := back (dim ps) p.factor.root.m p.factor.root.n
  let W := ((P.conj u).param f).mul (Q.param b)
  have hw : W.f = π₀ ∘ path (p::ps) := by
    funext x
    change u * P.f (f x) * u⁻¹ * Q.f (b x) = π₀ (path (p::ps) x)
    rw [hP,hQ]
    erw [expand ps p x]
    simp only [Function.comp_apply,map_mul,map_inv,u,inv_inv]
    rfl
  have hd (x) : W.D x = (P.conj u).D (f x) + Q.D (b x) := rfl
  refine ⟨W,hw,?_⟩
  obtain ⟨v,hv⟩ := surj ps (height R)
  refine separate (m := p.factor.root.m) (k := p.factor.root.n) W (weights ps v) (p.factor.root.α (shift ps v))
    (backward ps ha v hv) (by rw [hv]; exact p.factor.root.positive) (π₀ (axis C v))⁻¹
    (fun x ↦ ?_) (fun x h hx ↦ ?_) (fun x h hx ↦ ?_)
  · rw [hw,inv_inv,← map_inv]
    have he := congrArg π₀ (conjugate (p::ps) v x)
    rw [map_mul,map_mul] at he
    exact he
  · change f x = 0 at hx
    rw [hd,hx,map_zero,zero_add] at h
    exact hj (h.trans (map_zero _).symm)
  · change b x = 0 at hx
    rw [hd,hx,map_zero,add_zero] at h
    apply P.conjugate_inj u hi
    rw [map_zero]
    change T.read ((P.conj u).D (f x)) = 0
    rw [h,map_zero]

theorem immersion (ha : Ascending ps) (hp : ∀ p ∈ ps, Immersed T π₀ p.map) :
    Immersed T π₀ (path ps) := by
  induction ps with
  | nil => exact empty T π₀
  | cons p ps ih =>
    rw [Ascending] at ha
    exact extend ps p ha.2 (hp _ (List.mem_cons_self)) (ih ha.2
      (fun q hq ↦ hp _ (List.mem_cons_of_mem _ hq)))

def permute {l : ℕ} (p : Fin l ≃ Fin n) : Coord n →L[ℝ] Coord l :=
  ContinuousLinearMap.pi (fun i ↦ ContinuousLinearMap.proj (p i))

omit [IsTopologicalGroup H] [FiniteDimensional ℝ B] in
theorem permuted (p : Fin (dim ps) ≃ Fin n) (h : Immersed T π₀ (path ps)) :
    Immersed T π₀ (normalized ps p) := by
  obtain ⟨Q,hQ,hi⟩ := h
  refine ⟨Q.param (permute p),?_,fun x y he ↦ ?_⟩
  · exact congrArg (· ∘ permute p) hQ
  funext i
  obtain ⟨j,rfl⟩ := p.surjective i
  exact congrFun (hi he) j

end Raw
end BMSZ.Analysis.Positive.ClassicalRoots

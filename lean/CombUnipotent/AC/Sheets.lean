import CombUnipotent.AC.Module
import CombUnipotent.Analysis.IntegralFockAlgebraic
import CombUnipotent.Analysis.IntegralPolarLayers

/-! # Both central characters in JAMS Lemma 8.3

Use the quotient by the deck relations before applying the polynomial finiteness
theorem. This works for an arbitrary mixture of central characters.
-/

noncomputable section

namespace BMSZ.AC

open Module Analysis.SectionTen.Moment Fock OrbitFibre.Regular OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W M G H ι : Type*} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  [AddCommGroup M] [Module (Poly V) M] [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  {u : G → M →+ M} (d : Compatible s u)

def compactOp (d : Compatible s u) (g : G) : Module.End ℂ M where
  toFun := u g
  map_add' := map_add _
  map_smul' := d.linear g

def opposite (d : Compatible s u) (c : G) : Submodule (Poly V) M :=
  Submodule.span (Poly V) (Set.range fun m ↦ d.twist c m - m)

variable {c : G}

omit [IsScalarTower ℂ (Poly V) M] in
theorem opposite_stable (hc : ∀ g, c*g = g*c) : Stable u (opposite d c) := by
  intro g m hm
  induction hm using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨x,rfl⟩ := hm
    rw [map_sub,d.twist_apply,d.linear,← d.mul,← hc,d.mul]
    exact Submodule.subset_span ⟨u g x,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [d.semi]; exact Submodule.smul_mem _ _ hx

omit [IsScalarTower ℂ (Poly V) M] in
theorem opposite_eq (c : G) (x : M) :
    (opposite d c).mkQ (d.twist c x) = (opposite d c).mkQ x := by
  rw [← sub_eq_zero,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨x,rfl⟩)

theorem matched_regular (hr : Rational s (compactOp d))
    (hrep : s.rep c = 1) (hv : s.vacuum c = -1) (hc : ∀ g, c*g = g*c) :
    (d.quotient (opposite_stable d hc)).Algebraic := by
  let L := opposite d c
  intro y
  obtain ⟨m,rfl⟩ := L.mkQ_surjective y
  obtain ⟨A,B,ha,_,he⟩ := hr m
  refine ⟨_,ha.post (L.mkQ.restrictScalars ℂ),fun g ↦ ?_⟩
  let z := Infinitesimal.point (s.rep g).toLinearMap
  have h₁ : d.twist g m = A z + s.vacuum g • B z := he g
  have h₂ : d.twist c (d.twist g m) = A z - s.vacuum g • B z := by
    change (d.twist c * d.twist g) m = _
    rw [← map_mul,d.twist_apply]
    have e := he (c*g)
    rw [map_mul s.rep,hrep,one_mul,map_mul s.vacuum,hv,neg_one_mul,neg_smul,neg_smul,
      ← sub_eq_add_neg] at e
    rw [map_mul s.vacuum,hv,neg_one_mul,neg_smul]
    exact e
  have hsum : (2 : ℂ) • L.mkQ (A z) = (2 : ℂ) • L.mkQ (d.twist g m) := by
    rw [two_smul,two_smul]
    have hh : L.mkQ (d.twist c (d.twist g m)) = L.mkQ (d.twist g m) :=
      opposite_eq d c _
    rw [h₂] at hh
    nth_rw 1 [← hh]
    rw [h₁,map_sub,map_add]
    abel
  have eq := (smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0)) hsum
  change L.mkQ (A z) = s.vacuum g • L.mkQ (u g m)
  rw [eq,d.twist_apply,LinearMap.map_smul_of_tower]

omit [IsScalarTower ℂ (Poly V) M] in
theorem linear_regular (hr : Rational s (compactOp d)) (p : Poly V)
    (he : ∀ g, ev (s.rep g).toLinearMap p = s.vacuum g) : d.Algebraic := by
  intro m
  obtain ⟨A,B,ha,hb,h⟩ := hr m
  refine ⟨_,ha.add (Expression.smul
    (show Scalar (fun z ↦ MvPolynomial.eval z p) from ⟨p,fun _ ↦ rfl⟩) hb),fun g ↦ ?_⟩
  change A _ + ev (s.rep g).toLinearMap p • B _ = _
  rw [he]
  exact (h g).symm

variable [AddCommGroup W] [Module ℂ W] [Group H] {P : ClassicalSpace W} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  (U : PolynomialActions s t β a b)

omit [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)] in
include U in
theorem plain_deck (hi : Function.Injective β) (hrep : s.rep c = 1) (p : Pol ι) :
    U.underlying c p = p := by
  obtain ⟨r,hr,he⟩ := U.plain_eval c
  apply MvPolynomial.funext
  intro z
  have hz : r z = z := hi (by rw [hr,map_inv,hrep,inv_one]; rfl)
  exact (he z p).trans (congrArg (fun w ↦ MvPolynomial.eval w p) hz)

include U in
theorem kill_opposite (hi : Function.Injective β) (hrep : s.rep c = 1)
    (p : Pol ι) (m : M) (hm : m ∈ opposite d c) :
    (diagonal (Poly V) (Poly W) a u).mkQ (p ⊗ₜ[Poly V] m) = 0 := by
  induction hm using Submodule.span_induction generalizing p with
  | mem _ hm =>
    obtain ⟨x,rfl⟩ := hm
    rw [TensorProduct.tmul_sub,map_sub]
    have e := U.tensor_twist d c p x
    rw [plain_deck U hi hrep] at e
    change p ⊗ₜ[Poly V] d.twist c x = a c p ⊗ₜ[Poly V] u c x at e
    rw [e,diagonal_eq,sub_self]
  | zero => simp
  | add _ _ _ _ hx hy => rw [TensorProduct.tmul_add,map_add,hx,hy,add_zero]
  | smul r x _ hx => rw [← TensorProduct.smul_tmul]; exact hx _

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι]
  [IsScalarTower ℂ (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)]

include d U in
/-- Finiteness in the two matrix models of a compact cover. Twisted regularity
is imposed on the cover, with no central character restriction on the module. -/
theorem lemma_8_3 [Module.Finite (Poly V) M] (hs : Sheet s) (hr : Rational s (compactOp d))
    (C : Chart P Q α β) (hα : algebraMap (Poly V) (Pol ι) = pullback α β)
    (hβ : algebraMap (Poly W) (Pol ι) = pullback β α) :
    Module.Finite (Poly W) (Theta (Poly V) (Poly W) a u) := by
  rcases hs with ⟨p,hp⟩ | ⟨c,hrep,hv,_,hc⟩
  · exact U.lemma_8_3 d (linear_regular d hr p hp) C hα hβ
  let L := opposite d c
  let h := opposite_stable d hc
  have := U.lemma_8_3 (d.quotient h) (matched_regular d hr hrep hv hc) C hα hβ
  let T := diagonal (Poly V) (Poly W) a u
  let S := diagonal (Poly V) (Poly W) a h.modulo
  let p := Image.push L T.mkQ (kill_opposite d U C.injective hrep)
  have hk : S ≤ p.ker := by
    apply diagonal_le
    intro g x y
    obtain ⟨m,rfl⟩ := L.mkQ_surjective y
    exact diagonal_eq (Poly V) (Poly W) a u g x m
  refine Module.Finite.of_surjective (S.liftQ p hk) ?_
  intro y
  obtain ⟨z,hz⟩ := Image.push_onto L T.mkQ (kill_opposite d U C.injective hrep)
    T.mkQ_surjective y
  exact ⟨S.mkQ z,hz⟩

end BMSZ.AC

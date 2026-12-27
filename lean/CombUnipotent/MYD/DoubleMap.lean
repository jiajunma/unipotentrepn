import CombUnipotent.MYD.TypedTheta
import CombUnipotent.MYD.StarMarkLift
import CombUnipotent.Orbit.Nonvanishing

/-! # The double lifting identity on the free abelian group

This is the combinatorial part of Proposition 10.5. We fix the source
signature to specify the second lift. The source cycle can be virtual.
-/

noncomputable section
namespace BMSZ.Orbit.MYD
open BMSZ.Analysis SYD _root_.ILS _root_.ACResult
variable {s : Kind} {xs : DualPart} {p q : Signs} {v : MarkedCycle} {n : ℕ}

/-- The coefficients of the forgotten cycle are accumulated over all markings. -/
theorem forget_realize (A : _root_.ACResult) :
    forget A.realize = weighted A weak := by
  induction A with
  | nil => exact map_zero _
  | cons r A ih =>
    rw [show r :: A = [r] ++ A from rfl, realize_append, map_add, ih]
    have hr : realize [r] = r.1 • generator r.2 := by
      simp [realize, generator, Finsupp.smul_single]
    rw [hr, map_zsmul, forget_generator]
    simp [weighted,weak]

theorem theta_generator (γ : RootType) (p : Signs) (X : ILS) :
    linearTheta γ p.1 p.2 (generator X) = ((runLift X γ p).map generator).sum := by
  rw [linearTheta_generator]
  simp [runLift,realize, Function.comp_def]
  rfl

/-- Forget only after both ordinary lifts. -/
def twiceMap (γ : RootType) (p q : Signs) : MarkedCycle →ₗ[ℤ] SYD.Cycle :=
  forget.comp ((linearTheta γ.dualDescent q.1 q.2).comp (linearTheta γ p.1 p.2))

theorem twiceMap_generator (γ : RootType) (p q : Signs) (X : ILS) :
    twiceMap γ p q (generator X) = twice X γ p q := by
  simp only [twiceMap, twice, via, LinearMap.comp_apply, theta_generator,
    map_list_sum, List.map_map, Function.comp_def, forget_generator]
  rfl

/-- Both quaternionic lifts with the canonical nonnegative marks. -/
def twiceStarMap (s : Kind) (p q : Signs) : MarkedCycle →ₗ[ℤ] SYD.Cycle :=
  forget.comp ((starLift s.dual q).comp (starLift s p))

theorem twiceStarMap_generator (s : Kind) (p q : Signs) (X : ILS) :
    twiceStarMap s p q (generator X) = twiceNaive s X.unmark p q := by
  rw [twiceStarMap, LinearMap.comp_apply, LinearMap.comp_apply, starLift_forget,
    starLift_forget, forget_generator, signedNaive_basis, twiceNaive]
  unfold viaNaive
  split
  · rw [signedNaive_basis]
    rfl
  · rw [map_zero]

/-- Left side of Proposition 10.5. Here q is the final signature. -/
def doubleMap (s : Kind) (N : ℕ) (q : Signs) : MarkedCycle →ₗ[ℤ] SYD.Cycle :=
  let p := eqPair (N/2)
  match s with
  | .B => ∑ t ∈ signatures .B N, twiceMap .Bplus t q
  | .D => ∑ t ∈ signatures .D N, twiceMap .D t q
  | .C => twiceMap .C p q + (twiceMap .C p q).comp (linearTwist (-1) (-1))
  | .M => twiceMap .M p q + (twiceMap .M p q).comp (linearTwist (-1) (-1))
  | .Dstar => twiceStarMap .Dstar p q
  | .Cstar => ∑ t ∈ signatures .Cstar N, twiceStarMap .Cstar t q

theorem doubleMap_generator (s : Kind) (N k : ℕ) (X : ILS) :
    doubleMap s N (sig X.unmark + eqPair k) (generator X) = doubleWeak s N k X := by
  cases s <;> simp only [doubleMap, doubleWeak, LinearMap.sum_apply,
    LinearMap.add_apply, LinearMap.comp_apply, twist_generator, twiceMap_generator,
    twiceStarMap_generator]

/-- The unmarked shape and signature hypotheses on each point of the support. -/
def Sources (s : Kind) (xs : DualPart) (n : ℕ) (q : Signs) (v : MarkedCycle) : Prop :=
  ∀ x ∈ v.support, ∃ X : ILS, X.marked = x ∧
    Situation s xs X.unmark ∧ (cols X.unmark).sum = n ∧ sig X.unmark = q

theorem expansion (v : MarkedCycle) :
    (∑ x ∈ v.support, v x • Finsupp.single x (1 : ℤ)) = v := by
  simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
  exact v.sum_single

/-- To compare two integral operators at a cycle it suffices to test its support. -/
theorem ext_on_support {M : Type*} [AddCommGroup M] [Module ℤ M]
    {f g : MarkedCycle →ₗ[ℤ] M}
    (h : ∀ x ∈ v.support, f (Finsupp.single x 1) = g (Finsupp.single x 1)) : f v = g v := by
  calc
    f v = f (∑ x ∈ v.support, v x • Finsupp.single x (1 : ℤ)) := by rw [expansion]
    _ = g (∑ x ∈ v.support, v x • Finsupp.single x (1 : ℤ)) := by
      rw [map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [map_zsmul, map_zsmul, h x hx]
    _ = g v := by rw [expansion]

/-- All four cases of Proposition 10.5 for virtual marked cycles. -/
theorem prop_10_5_linear (h : Sources s xs n q v) (hn : quaternionic s → xs.sum % 2 = 0) :
    let k := kappa s xs.sum n
    doubleMap s xs.sum (q + eqPair k) v =
      doubleFactor s • inductionMap s.dual k (forget v) := by
  intro k
  refine ext_on_support (v := v) (f := doubleMap s xs.sum (q + eqPair k))
    (g := doubleFactor s • (inductionMap s.dual k).comp forget) ?_
  intro x hx
  obtain ⟨X,rfl,hs,rfl,rfl⟩ := h x hx
  rw [← generator, doubleMap_generator, LinearMap.smul_apply, LinearMap.comp_apply,
    forget_generator, inductionMap_basis]
  exact prop_10_5_term hs hn

end BMSZ.Orbit.MYD

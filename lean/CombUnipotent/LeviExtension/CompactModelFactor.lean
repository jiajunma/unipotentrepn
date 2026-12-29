import CombUnipotent.LeviExtension.CompactModelQuotient
import CombUnipotent.LeviExtension.CompactModelBasic

/-! # Gluing the normalized values along a parabolic factorization -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}
  {S : Sections D X Y}

variable {f : K → X.V}

theorem normalizedOperator_mul (m : LeviLaw S) (p q : Q) (x : X.V) :
    normalizedOperator S (p*q) x =
      normalizedOperator S p (normalizedOperator S q x) := by
  change (Real.sqrt (D.δ (p*q)) : ℂ) • X.act (S.levi (p*q)) x =
    (Real.sqrt (D.δ p) : ℂ) • X.act (S.levi p)
      ((Real.sqrt (D.δ q) : ℂ) • X.act (S.levi q) x)
  rw [modulus_product D p q,m.mul,map_smul,mul_smul]

theorem normalizedOperator_overlap (h : TrivialOverlap D) (hf : CompactLaw S f)
    {q : Q} {k : K} (e : (q : G) = k) (l : K) :
    normalizedOperator S q (f l) = f (k*l) := by
  rw [hf q k e]
  change (Real.sqrt (D.δ q) : ℂ) • X.act (S.levi q) (f l) = _
  rw [h q k e,Real.sqrt_one,Complex.ofReal_one,one_smul]

/-- No regularity of the two selections in the decomposition is used. -/
theorem normalizedOperator_factor (m : LeviLaw S) (h : TrivialOverlap D)
    (hf : CompactLaw S f) {p q : Q} {k l : K}
    (e : (p : G) * k = (q : G) * l) :
    normalizedOperator S p (f k) = normalizedOperator S q (f l) := by
  have he : ((q⁻¹ * p : Q) : G) = (↑(l*k⁻¹) : G) := by
    change (q : G)⁻¹ * (p : G) = (l : G) * (k : G)⁻¹
    rw [eq_mul_inv_iff_mul_eq,mul_assoc,e,inv_mul_cancel_left]
  calc
    normalizedOperator S p (f k) = normalizedOperator S (q * (q⁻¹*p)) (f k) := by
      rw [mul_inv_cancel_left]
    _ = _ := by
      rw [normalizedOperator_mul m,normalizedOperator_overlap h hf he,inv_mul_cancel_right]

theorem extendCompact_factor (m : LeviLaw S) (h : TrivialOverlap D) (hf : CompactLaw S f)
    (p : Q) (k : K) :
    extendCompact S f (p*k) = normalizedOperator S p (f k) :=
  normalizedOperator_factor m h hf (D.factor _)

theorem extendCompact_restrict (m : LeviLaw S) (h : TrivialOverlap D)
    (hf : CompactLaw S f) (k : K) : extendCompact S f k = f k := by
  simpa only [Subgroup.coe_one,one_mul,normalizedOperator_one m] using
    extendCompact_factor m h hf 1 k

theorem extendCompact_covariant (m : LeviLaw S) (h : TrivialOverlap D)
    (hf : CompactLaw S f) : Covariant S (extendCompact S f) := by
  intro q a
  change extendCompact S f (q*a) = normalizedOperator S q (extendCompact S f a)
  have he : (q : G)*a = ((q * D.q a : Q) : G) * (D.κ a : G) := by
    rw [Subgroup.coe_mul,mul_assoc,D.factor]
  rw [he,extendCompact_factor m h hf,normalizedOperator_mul m]
  rfl

/-- Restriction of all smooth sections to the compact group is
onto the compact transformation law. -/
theorem compact_restrict {A : Set (ℝ → K)}
    (s : CompactSections S A) (m : LeviLaw S) (h : TrivialOverlap D)
    (hf : CompactLaw S f) (hs : Smooth A f) :
    ∃! y, ∀ k : K, S.realize y k = f k := by
  have ht : (fun k : K ↦ extendCompact S f k) = f :=
    funext (extendCompact_restrict m h hf)
  obtain ⟨y,hy⟩ := s.onto _ (extendCompact_covariant m h hf) (by rw [ht]; exact hs)
  refine ⟨y,fun k ↦ (hy _).trans (extendCompact_restrict m h hf k),fun z hz ↦ ?_⟩
  apply sub_eq_zero.mp
  apply S.separates
  intro k
  rw [map_sub,sub_apply,hz,hy,extendCompact_restrict m h hf,sub_self]

end BMSZ.Theory.LeviExtension

import CombUnipotent.AC.Orbit
import CombUnipotent.Analysis.IntegralThetaIdeal

/-! # Determinants of powers and a simultaneous lower rank test -/

noncomputable section

namespace BMSZ.AC
open Module LinearMap Orbit Orbit.Levi Analysis.SectionTen.Moment
open scoped Classical

variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {xs : DualPart} {x y : Module.End ℂ W}

/-- Exactly the positive powers having positive prescribed rank. -/
def testedPowers (xs : DualPart) : Finset ℕ :=
  (Finset.range xs.length).filter fun i ↦ 0 < i ∧ 0 < (xs.drop i).sum

/-- A minor with arbitrary linear row and column coordinates. The
determinant is taken on the image of the reference power. -/
def PowerMinor (x : Module.End ℂ W) (i : ℕ) (q : Poly W) : Prop :=
  ∃ (p : W →ₗ[ℂ] range (x ^ i)) (s : range (x ^ i) →ₗ[ℂ] W),
    p.comp ((x ^ i).comp s) = LinearMap.id ∧
    ∀ y, ev y q = LinearMap.det (p.comp ((y ^ i).comp s))

theorem power_minor (x : Module.End ℂ W) (i : ℕ) :
    ∃ q : Poly W, PowerMinor x i q := by
  obtain ⟨p,s,h⟩ := section_on_range (x ^ i)
  obtain ⟨q,hq⟩ := write_poly (Zariski.power_det i p s)
  exact ⟨q,p,s,h,hq⟩

theorem PowerMinor.normalized {i : ℕ} {q : Poly W} (h : PowerMinor x i q) :
    ev x q = 1 := by
  obtain ⟨p,s,h,hq⟩ := h
  rw [hq,h,LinearMap.det_id]

theorem PowerMinor.lower {i : ℕ} {q : Poly W} (h : PowerMinor x i q) (hy : ev y q ≠ 0) :
    powerRank x i ≤ powerRank y i := by
  obtain ⟨p,s,_,hq⟩ := h
  by_contra! ht
  apply hy
  rw [hq]
  exact minor_zero ht p s (y ^ i).rangeRestrict (y ^ i).range.subtype

/-- The product is one in the polynomial ring for a vacuous test. -/
def RankProduct (xs : DualPart) (x : Module.End ℂ W) (q : Poly W) : Prop :=
  ∃ f : ℕ → Poly W, (∀ i, PowerMinor x i (f i)) ∧ q = ∏ i ∈ testedPowers xs, f i

theorem rank_product (xs : DualPart) (x : Module.End ℂ W) :
    ∃ q, RankProduct xs x q := by
  choose f hf using power_minor x
  exact ⟨_,f,hf,rfl⟩

variable {q : Poly W}

theorem RankProduct.normalized (h : RankProduct xs x q) : ev x q = 1 := by
  obtain ⟨f,hf,rfl⟩ := h
  rw [map_prod]
  exact Finset.prod_eq_one fun i _ ↦ (hf i).normalized

theorem RankProduct.vacuous (h : RankProduct xs x q) (he : testedPowers xs = ∅) : q = 1 := by
  obtain ⟨_,_,rfl⟩ := h
  rw [he,Finset.prod_empty]

theorem RankProduct.lower (h : RankProduct xs x q) (hx : HasColumns x xs)
    (hy : ev y q ≠ 0) (i : ℕ) : (xs.drop i).sum ≤ powerRank y i := by
  obtain ⟨f,hf,rfl⟩ := h
  by_cases hi : i = 0
  · rw [← hx,hi,Orbit.rank_zero,Orbit.rank_zero]
  by_cases hs : 0 < (xs.drop i).sum
  · have hl : i < xs.length := by
      by_contra! hn
      simp [List.drop_eq_nil_of_le hn] at hs
    have hm : i ∈ testedPowers xs :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl,Nat.pos_of_ne_zero hi,hs⟩
    rw [← hx]
    apply (hf i).lower
    intro he
    exact hy (by rw [map_prod]; exact Finset.prod_eq_zero hm he)
  exact (Nat.eq_zero_of_not_pos hs).trans_le (Nat.zero_le _)

theorem RankProduct.detects (h : RankProduct xs x q) (hx : x ∈ shape P xs)
    (hy : y ∈ shapeClosure P xs) (hne : ev y q ≠ 0) : y ∈ shape P xs := by
  obtain ⟨hg,hl⟩ := closure_rank P xs hy
  exact ⟨hg,fun i ↦ le_antisymm (hl i) (h.lower hx.2 hne i)⟩

/-- The full orbit test includes both components in the very even case. -/
theorem rank_open (hx : x ∈ shape P xs) :
    ∃ q : Poly W, RankProduct xs x q ∧ ev x q = 1 ∧
      ∀ y ∈ shapeClosure P xs, ev y q ≠ 0 → y ∈ shape P xs := by
  obtain ⟨q,hq⟩ := rank_product xs x
  exact ⟨q,hq,hq.normalized,fun _ hy hn ↦ hq.detects hx hy hn⟩

/-- At the zero orbit all positive powers have rank zero. This includes
the zero dimensional space and all lists padded by zero columns. -/
theorem RankProduct.at_zero (h : RankProduct xs (0 : Module.End ℂ W) q)
    (hx : HasColumns (0 : Module.End ℂ W) xs) : q = 1 := by
  apply h.vacuous
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨_,hi,hs⟩ := Finset.mem_filter.mp hi
  rw [← hx,powerRank,zero_pow hi.ne',range_zero,finrank_bot] at hs
  exact lt_irrefl _ hs

/-- A cover indexed by the actual orbit. If the shape is absent the
family is empty. No auxiliary representative is required. -/
theorem rank_cover (P : ClassicalSpace W) (xs : DualPart) :
    ∃ q : shape P xs → Poly W, (∀ x, RankProduct xs x.val (q x)) ∧
      ∀ y ∈ shapeClosure P xs, y ∈ shape P xs ↔ ∃ x, ev y (q x) ≠ 0 := by
  choose q h using fun x : shape P xs ↦ rank_product xs x.val
  refine ⟨q,h,fun y hy ↦ ⟨fun hs ↦ ⟨⟨y,hs⟩,?_⟩,?_⟩⟩
  · exact (h ⟨y,hs⟩).normalized.trans_ne one_ne_zero
  · rintro ⟨x,hn⟩
    exact (h x).detects x.prop hy hn

end BMSZ.AC

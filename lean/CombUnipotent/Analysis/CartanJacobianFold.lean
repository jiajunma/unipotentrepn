import CombUnipotent.Analysis.CartanJacobianEmpty

/-!
# Folding the signed chamber

Changing between signed coordinates and singular values in split D
doubles the normalization. The last wall has measure zero even in the
absence of a root proportional to the last coordinate.
-/

noncomputable section
namespace BMSZ.Analysis.Polar

open Real MeasureTheory Set RootDensity
open scoped ENNReal

variable {n : ℕ}

def mirror (i : Fin n) (x : Coord n) (j : Fin n) : ℝ := if j = i then -x j else x j

theorem mirror_volume (i : Fin n) : MeasurePreserving (mirror i) volume volume := by
  refine measurePreserving_pi (fun _ : Fin n ↦ (volume : Measure ℝ))
    (fun _ : Fin n ↦ (volume : Measure ℝ))
    (f := fun j x ↦ if j = i then -x else x) fun j ↦ ?_
  by_cases h : j = i
  · simpa only [h,ite_true] using (Measure.measurePreserving_neg (volume : Measure ℝ))
  · simp only [h,ite_false]
    exact MeasurePreserving.id _

variable (R : Signature) (i : Fin R.rank)

theorem mirror_product (hd : R.kind = .D) (he : R.p = R.q)
    (hi : ∀ j, j ≤ i) (x : Coord R.rank) :
    R.rootProd sinh (mirror i x) = R.rootProd sinh x := by
  simp only [Signature.rootProd,Signature.short,Signature.long,hd,he,tsub_self,
    zero_add,pow_zero,mul_one]
  refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun k hk ↦ ?_
  have hj := (lt_of_lt_of_le (Finset.mem_Ioi.mp hk) (hi k)).ne
  by_cases h : k = i
  · simp only [mirror,h,hj,ite_true,ite_false,← sub_eq_add_neg,sub_neg_eq_add,mul_comm]
  · simp [mirror,hj,h]

theorem mirror_chamber (hd : R.kind = .D) (he : R.p = R.q)
    (hi : ∀ j, j ≤ i) (x : Coord R.rank) :
    mirror i x ∈ R.chamber ↔ x ∈ R.chamber := by
  have h (t : Coord R.rank) (ht : t ∈ R.chamber) : mirror i t ∈ R.chamber := by
    refine ⟨fun j k hj ↦ ?_, fun _ ↦ .inr ⟨hd,he⟩⟩
    have hn := (lt_of_lt_of_le hj (hi k)).ne
    by_cases hk : k = i <;> simpa [mirror,hk,hn] using ht.1 j k hj
  refine ⟨fun hx ↦ ?_, h x⟩
  have h' : mirror i (mirror i x) = x := by ext j; by_cases hj : j = i <;> simp [mirror,hj]
  exact h' ▸ h _ hx

theorem abs_chamber (hi : ∀ j, j ≤ i) {x : Coord R.rank} (hx : x ∈ R.chamber)
    (hp : 0 ≤ x i) : (fun j ↦ |x j|) = x := by
  ext j
  rcases (hi j).eq_or_lt with rfl|hj
  · exact abs_of_nonneg hp
  · exact abs_of_nonneg ((abs_nonneg _).trans (hx.1 j i hj))

variable {G : Type*} [MeasurableSpace G] {dg : Measure G} {t : G → Coord R.rank}
    (L : Symplectic.Formula R t dg)

def fold (hd : R.kind = .D) (he : R.p = R.q) (hi : ∀ j, j ≤ i)
    (hS : ∀ x, mirror i x ∈ L.region ↔ x ∈ L.region) :
    Symplectic.Formula R (fun g j ↦ |t g j|) dg := by
  let V := L.region ∩ {x | 0 ≤ x i}
  have hV : MeasurableSet V :=
    L.meas.inter (isClosed_le continuous_const (continuous_apply i)).measurableSet
  refine ⟨V, inter_subset_left.trans L.subset, hV, L.b + L.b, add_pos L.pos L.pos,?_⟩
  intro f hf hn
  let a (x : Coord R.rank) := ENNReal.ofReal (f x * R.restricted V L.b x)
  have ha : Measurable a :=
    (hf.mul (((continuous_const.mul (root_cont R)).measurable).indicator hV)).ennreal_ofReal
  let d (x : Coord R.rank) := (fun j ↦ |x j|)
  have hd' : Measurable d := by unfold d; fun_prop
  change (∫⁻ g, ENNReal.ofReal ((f ∘ d) (t g)) ∂dg) = _
  rw [L.integral _ (hf.comp hd') (fun _ ↦ hn _)]
  trans ∫⁻ x, a x + a (mirror i x)
  · refine lintegral_congr_ae ?_
    filter_upwards [show ∀ᵐ x ∂volume, x ∉ walls R from
      ae_iff.mpr (by simpa using walls_null R)] with x hx
    have hnz : x i ≠ 0 := fun h ↦ hx (.inr (mem_iUnion.mpr ⟨i,h⟩))
    have hxi : mirror i x i = -x i := by simp [mirror]
    by_cases hy : x ∈ L.region
    · rcases hnz.lt_or_gt with h|h
      · have ha' : d x = mirror i x := by
          have h' := abs_chamber R i hi (L.subset ((hS _).mpr hy))
            (by rw [hxi]; exact neg_nonneg.mpr h.le)
          refine Eq.trans ?_ h'
          ext j
          by_cases hj : j = i <;> simp [d,mirror,hj]
        have hmem : mirror i x ∈ V := ⟨(hS _).mpr hy,by
          change 0 ≤ mirror i x i; rw [hxi]; exact neg_nonneg.mpr h.le⟩
        have hnmem : x ∉ V := fun h' ↦ h.not_ge h'.2
        simp only [a,Function.comp_apply,ha',Signature.restricted,indicator_of_mem hy,
          indicator_of_mem hmem,indicator_of_notMem hnmem,mul_zero,ENNReal.ofReal_zero,
          zero_add,mirror_product R i hd he hi]
      · have ha' : d x = x := abs_chamber R i hi (L.subset hy) h.le
        have hmem : x ∈ V := ⟨hy,h.le⟩
        have hnmem : mirror i x ∉ V := fun h' ↦
          (neg_lt_zero.mpr h).not_ge (hxi ▸ (show 0 ≤ mirror i x i from h'.2))
        simp only [a,Function.comp_apply,ha',Signature.restricted,indicator_of_mem hy,
          indicator_of_mem hmem,indicator_of_notMem hnmem,mul_zero,ENNReal.ofReal_zero,add_zero]
    · have hnmem : x ∉ V := fun h' ↦ hy h'.1
      have hnmem' : mirror i x ∉ V := fun h' ↦ hy ((hS _).mp h'.1)
      simp only [a,Signature.restricted,indicator_of_notMem hy,
        indicator_of_notMem hnmem,indicator_of_notMem hnmem',mul_zero,ENNReal.ofReal_zero,add_zero]
  · rw [lintegral_add_left ha,(mirror_volume i).lintegral_comp ha,← lintegral_add_left ha]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ V
    · simp only [a,Signature.restricted,indicator_of_mem hx,add_mul,mul_add]
      exact (ENNReal.ofReal_add (mul_nonneg (hn x) (mul_nonneg L.pos.le
        (R.product_bound x (L.subset hx.1)).1)) (mul_nonneg (hn x) (mul_nonneg L.pos.le
        (R.product_bound x (L.subset hx.1)).1))).symm
    · simp [a,Signature.restricted,hx]

end BMSZ.Analysis.Polar

import CombUnipotent.Theory.WavefrontColumnCombine

/-! # Propagation of the two translation identities to the column vectors -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {P K : Subgroup G} {dp : Measure P}
    {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [PolynormableSpace ℂ E] [T2Space E]
    {W : P →* (E →L[ℂ] E)} {f : G → ℂ}
    {ρ : Action G} (e : G → ρ.V →L[ℂ] E)
    (hr : ∀ h g y, e g (ρ.act h y) = e (g*h) y)
    (he : ∀ y z, (∀ g, e g y = e g z) → y = z)
    {T : K → E → ρ.V}
    (r : ∀ t x h, Frechet.Represents dp (vector W f t.val x h) (e h (T t x)))

include he r
include hr in
theorem left_shift (D : Samples (fun g ↦ fun k : K ↦ f (k.val⁻¹*g)))
    (t : K) (x : E) (k : K) :
    ρ.act k.val (T t x) = ∑ i, D.b i k • ρ.act (D.s i).val (T t x) := by
  apply he
  intro h
  simp only [map_sum,map_smul,hr]
  refine finite_integral (r t x (h*k.val)) (fun i ↦ r t x (h*(D.s i).val))
    (fun i ↦ D.b i k) ?_
  intro p
  simp only [vector,entry,mul_inv_rev,mul_assoc,smul_smul]
  have hd := D.reconstruct (h⁻¹*(p.val*t.val)) k
  rw [hd,Finset.sum_smul]

theorem right_shift (D : Samples (fun g ↦ fun k : K ↦ f (g*k.val)))
    (t : K) (x : E) :
    T t x = ∑ i, D.b i t • T (D.s i) x := by
  apply he
  intro h
  simp only [map_sum,map_smul]
  refine finite_integral (r t x h) (fun i ↦ r (D.s i) x h) (fun i ↦ D.b i t) ?_
  intro p
  simp only [vector,entry,smul_smul]
  have hd := D.reconstruct (h⁻¹*p.val) t
  rw [hd,Finset.sum_smul]

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column

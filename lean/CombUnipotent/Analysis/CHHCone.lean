import CombUnipotent.Analysis.CHHMatrix

/-! # The convex cone of compressed regular coefficients -/

noncomputable section
namespace BMSZ.Analysis.Positive.CHH
open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {dg : Measure G} [dg.IsHaarMeasure]
  {D : Set G} [CompactSpace D] {r : ℕ}
  {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] {τ : Action G Q}

variable (D dg)
omit [CompactSpace D]

theorem packet_add (P R : Packet G r) :
    packet D dg P + packet D dg R ∈ Set.range (packet D dg) := by
  let Q : Packet G r :=
    ⟨P.n + R.n, Fin.append P.f R.f, by
      intro a
      refine Fin.addCases ?_ ?_ a
      · intro b
        simp only [Fin.append_left]
        exact P.good b
      · intro b
        simp only [Fin.append_right]
        exact R.good b⟩
  refine ⟨Q, ?_⟩
  ext i j g
  simp only [packet, Packet.entry,Q,ContinuousMap.coe_mk, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right, Pi.add_apply,add_apply]

theorem packet_smul (P : Packet G r) {t : ℝ} (ht : 0 ≤ t) :
    t • packet D dg P ∈ Set.range (packet D dg) := by
  let s := (Real.sqrt t : ℂ)
  let R : Packet G r :=
    ⟨P.n, fun a i x ↦ s * P.f a i x, fun a i ↦
      ⟨continuous_const.mul (P.good a i).1,
        (P.good a i).2.smul_left (f := fun _ ↦ s)⟩⟩
  have he (f h : G → ℂ) (g : G) :
      regCoeff dg (fun x ↦ s * f x) (fun x ↦ s * h x) g = t • regCoeff dg f h g := by
    rw [regCoeff,regCoeff,Complex.real_smul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    have hs : star s * s = (t:ℂ) := by
      simp only [s,Complex.star_def,Complex.conj_ofReal,← sq,← Complex.ofReal_pow,Real.sq_sqrt ht]
    rw [star_mul,← hs]
    ring
  refine ⟨R, ?_⟩
  ext i j g
  simp only [packet,Packet.entry,R,ContinuousMap.coe_mk,Pi.smul_apply,smul_apply,
    he,Finset.smul_sum]

theorem convex_packet :
    Convex ℝ (Set.range (packet D dg (r := r))) := by
  rintro _ ⟨P,rfl⟩ _ ⟨R,rfl⟩ a b ha hb _
  obtain ⟨A,h⟩ := packet_smul dg D P ha
  obtain ⟨B,k⟩ := packet_smul dg D R hb
  rw [← h,← k]
  exact packet_add dg D A B

theorem packet_single {f : Fin r → G → ℂ} (hf : Good f) :
    regular D dg hf hf ∈ Set.range (packet D dg) := by
  refine ⟨⟨1, fun _ ↦ f, fun _ ↦ hf⟩, ?_⟩
  ext i j g
  simp [packet, Packet.entry, regular]

theorem packet_zero : (0 : Test D r) ∈ Set.range (packet D dg) := by
  refine ⟨⟨0, Fin.elim0, fun a ↦ Fin.elim0 a⟩, ?_⟩
  ext i j g
  simp [packet, Packet.entry]

end BMSZ.Analysis.Positive.CHH

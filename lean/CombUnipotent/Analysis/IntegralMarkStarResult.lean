import CombUnipotent.Analysis.IntegralMarkStarKernel

/-! # Proposition 9.4 for both quaternionic types and arbitrary defect -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace.MomentTangent
open BMSZ.Analysis.SectionTen.Moment

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {p : Module.End ℂ V} {q : Module.End ℂ W}
  {U A : Submodule ℂ V} {Z : Submodule ℂ W}

open BMSZ.Orbit.SYD BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta _root_.ILS
variable {E F R : ILS} {γ : RootType} {n : ℕ} {a : ℂ} {j : ℤ}
variable {H G : Type*} [Group H] [Group G]
  {s : Cover G D} {t : Cover H C} {i : G} {k : H}
variable {η : G →* ℂ} {ν : H →* ℂ} {w z : Signs}
  {χ : G → ℂ} {y : Module.End ℂ W}
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized

variable {M : Type*} [AddCommGroup M] [Module (Poly W) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly W) M] {u : G → M →+ M}
  {d : Polarized.Compatible s u}
variable {xs : DualPart} (r : Reading s (C.momentRight D f) E 1 χ)
  (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
  (hx : HasColumns (C.momentLeft D f) xs)
  (hy : Below (C.momentRight D f) (DualPart.momentDescent xs (finrank ℂ W)))
  (h : DualPart.RegularDescent xs (finrank ℂ W))

variable (hε : D.ε = -D.d)
  (hE : Fits D (C.momentRight D f) E) (hF : Fits C (C.momentLeft D f) F)
  (v : StarVacuum s t) (L : Line d (C.momentRight D f) χ) (ha : LinearAdmissible r)

include hd hf hx hy h hE hF in
theorem star_even {b : BMSZ.Analysis.Kind} (hb : quaternionic b)
    (hu : MYD.Typed b.dual E) (ht : MYD.Typed b F) :
    finrank ℂ W - xs.tail.sum = 2 * ((finrank ℂ W - xs.tail.sum)/2) := by
  have hh : RowOK b.dual (sig E.unmark - sig F.unmark.tail) :=
    RowOK.sub hu.signed.signature ht.signed.tail.signature
  rw [defect_eq hd hf hx hE hF (full_image hd h hx hy)]
  cases b <;> simp_all only [RowOK,BMSZ.Analysis.Kind.dual,quaternionic,oddFree,
    Bool.false_eq_true,ite_true,ite_false,bothEven,true_implies] <;> omega

include hd hf hx hy h hε v L ha in
theorem star_line :
    Nonempty (Output d t f ≃ₗ[ℂ] ℂ) ∧
    (∀ p ∈ central C (C.momentLeft D f), (∃ q, Joint C D f p q) ∧
      ∀ q, Joint C D f p q → vacuumTwice C D p q +
        2 * ∑ n ∈ r.support, rowWeight r q n = tr (ad p) (central C (C.momentLeft D f))) := by
  refine ⟨⟨L.outputEquiv t (survives_star r hd hf hx hy h hε v ha)⟩,fun p hp ↦
    ⟨joint_lift hd hf (full_image hd h hx hy) hp,fun q m ↦ ?_⟩⟩
  simpa only [weightTwice,sourceBit,reduceCtorEq,or_self,ite_false,Int.cast_zero,zero_mul,zero_add]
    using m.lemma_8_23 r hd hf hx hy h (ha.toAdmissible (.inl rfl))

open scoped Classical
include hd hf hx hy h hε hE hF v L ha

theorem proposition_9_4_cStar (_hD : D.d = -1)
    (hu : MYD.Typed .Dstar E) (ht : MYD.Typed .Cstar F) :
    cStar C.gradingSignature ((finrank ℂ W - xs.tail.sum)/2) (generator E) F.marked =
      if Nontrivial (Output d t f) then 1 else 0 := by
  have hs := shape_of_fit (C.momentRight_mem_p D hd f hf) (source_columns hx hy h) hE
  rw [DualPart.momentDescent,star_even hd hf hx hy h hE hF (b := .Cstar) rfl hu ht] at hs
  have hz := (L.survives_iff t).mpr (survives_star r hd hf hx hy h hε v ha)
  rw [signature_eq (C.momentLeft_mem_p D hd f hf) hx.nilpotent hF,
    cStar_coeff hx.sorted hu ht hs (shape_of_fit (C.momentLeft_mem_p D hd f hf) hx hF),
    ite_eq_left (signed_descent hd hf (full_image hd h hx hy) hE hF),ite_eq_left hz]

theorem proposition_9_4_dStar (hD : D.d = 1)
    (hu : MYD.Typed .Cstar E) (ht : MYD.Typed .Dstar F) :
    dStar xs ((finrank ℂ W - xs.tail.sum)/2) (generator E) F.marked =
      if Nontrivial (Output d t f) then 1 else 0 := by
  have hs := shape_of_fit (C.momentRight_mem_p D hd f hf) (source_columns hx hy h) hE
  rw [DualPart.momentDescent,star_even hd hf hx hy h hE hF (b := .Dstar) rfl hu ht] at hs
  have hz := (L.survives_iff t).mpr (survives_star r hd hf hx hy h hε v ha)
  have hp : Partition (BMSZ.Orbit.orthogonal .Dstar) xs :=
    hx.partition (C.momentLeft_mem_p D hd f hf).1 (by rw [hD,hd.ε_eq,neg_inj] at hε; exact hε)
  rw [dStar_coeff hp hu ht hs (shape_of_fit (C.momentLeft_mem_p D hd f hf) hx hF),
    ite_eq_left (signed_descent hd hf (full_image hd h hx hy) hE hF),ite_eq_left hz]

end BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

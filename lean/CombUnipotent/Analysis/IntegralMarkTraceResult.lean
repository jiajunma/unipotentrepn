import CombUnipotent.Analysis.IntegralMarkTraceShape

/-! # Proposition 9.4 on every ordinary geometric summand -/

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
variable {xs : DualPart} (r : Reading s (C.momentRight D f) E η χ)
  (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
  (hx : HasColumns (C.momentLeft D f) xs)
  (hy : Below (C.momentRight D f) (DualPart.momentDescent xs (finrank ℂ W)))
  (h : DualPart.RegularDescent xs (finrank ℂ W))

variable (hg : C.d = ordinaryGrade (ordinary γ)) (hε : C.ε = C.d)
  (hE : Fits D (C.momentRight D f) E) (hF : Fits C (C.momentLeft D f) F)
  (ht : MYD.Typed (ordinary γ) F) (hu : MYD.Typed (ordinary γ).dual E)
  (v : Vacuum s t γ D.gradingSignature C.gradingSignature η ν)
  (L : Line d (C.momentRight D f) χ) (ha : Admissible r γ)

include hd hf hx hy h hE hF ht hu in
theorem defect_even (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D) :
    finrank ℂ W - xs.tail.sum = 2*((finrank ℂ W - xs.tail.sum)/2) := by
  have hk := full_image hd h hx hy
  have hm := (signed_descent hd hf hk hE hF).cut.sign
  have hh : RowOK (ordinary γ).dual (sig E.unmark - sig F.unmark.tail) :=
    RowOK.sub hu.signed.signature ht.signed.tail.signature
  rw [defect_eq hd hf hx hE hF hk]
  have he : (sig E.unmark - sig F.unmark.tail).1 =
      (sig E.unmark - sig F.unmark.tail).2 := by
    rcases ho with rfl|rfl|rfl <;> exact hh
  omega

open scoped Classical
include hd hf hx hy h hg hε hE hF ht hu v L ha

theorem proposition_9_4_ordinary :
    HasMark d t ν F f ↔
      Descends F.unmark E.unmark ∧ MYD.Theta.Compatible γ (sig E.unmark) E F := by
  have hz := signature_eq (C.momentLeft_mem_p D hd f hf) hx.nilpotent hF
  have hw := signature_eq (C.momentRight_mem_p D hd f hf) (source_columns hx hy h).nilpotent hE
  rw [← hw]
  exact output_iff r v hd hf (full_image hd h hx hy) hx.nilpotent hg L hε hE hF ht hu
    (deleted_cancellation r hd hf hx hy h ha hg) hz

theorem proposition_9_4_bd (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D) :
    bdCorrected γ C.gradingSignature.1 C.gradingSignature.2
      ((finrank ℂ W - xs.tail.sum)/2) (generator E) F.marked =
      if HasMark d t ν F f then 1 else 0 := by
  have hz := signature_eq (C.momentLeft_mem_p D hd f hf) hx.nilpotent hF
  have hs := shape_of_fit (C.momentRight_mem_p D hd f hf) (source_columns hx hy h) hE
  rw [DualPart.momentDescent,defect_even hd hf hx hy h hE hF ht hu ho] at hs
  exact output_bd r v hd hf (full_image hd h hx hy) hx.nilpotent hg L hε hE hF ht hu
    (deleted_cancellation r hd hf hx hy h ha hg) ho hx.sorted hs
    (shape_of_fit (C.momentLeft_mem_p D hd f hf) hx hF) hz

theorem proposition_9_4_cm (hc : γ = .C ∨ γ = .M) :
    cm γ (γ.cmExponent (intPair (sig E.unmark))) (finrank ℂ W - xs.tail.sum)
      (diagonal xs) (generator E) F.marked = if HasMark d t ν F f then 1 else 0 := by
  have hz := signature_eq (C.momentLeft_mem_p D hd f hf) hx.nilpotent hF
  have hw := signature_eq (C.momentRight_mem_p D hd f hf) (source_columns hx hy h).nilpotent hE
  rw [← hw]
  exact output_cm r v hd hf (full_image hd h hx hy) hx.nilpotent hg L hε hE hF ht hu
    (deleted_cancellation r hd hf hx hy h ha hg) hc hx.sorted
    (shape_of_fit (C.momentRight_mem_p D hd f hf) (source_columns hx hy h) hE)
    (shape_of_fit (C.momentLeft_mem_p D hd f hf) hx hF) hz

end BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

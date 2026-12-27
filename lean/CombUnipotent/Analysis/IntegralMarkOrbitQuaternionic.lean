import CombUnipotent.Analysis.IntegralMarkOrbitOrdinary

/-! # Proposition 9.4 for fixed quaternionic source and target real forms -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Graded
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}

open BMSZ.Orbit.SYD BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta _root_.ILS
variable {γ : RootType}
variable {H G : Type*} [Group H] [Group G]
  {s : Cover G D} {t : Cover H C} {i : G} {k : H}
variable {η : G →* ℂ} {ν : H →* ℂ} {w z : Signs}
  {χ : G → ℂ}
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized

variable {M : Type*} [AddCommGroup M] [Module (Poly W) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly W) M] {u : G → M →+ M}
  {d : Polarized.Compatible s u}

open Infinitesimal
variable {xs : DualPart} (hd : C.IsHoweDual D)
  (hx : x ∈ C.p) (hy : y ∈ D.p)
  (hc : HasColumns x xs) (hc' : HasColumns y (DualPart.momentDescent xs (finrank ℂ W)))
  (h : DualPart.RegularDescent xs (finrank ℂ W))
  (hE : Fits D y E) (hF : Fits C x F) (L : Line d y χ)
open scoped Classical

variable (r : Reading s y E 1 χ) (v : StarVacuum s t) (ha : LinearAdmissible r)

include hd hx hy hc hc' h hE hF L v ha

theorem global_cStar (hr : Realizes C .Cstar)
    (hu : MYD.Typed .Dstar E) (ht : MYD.Typed .Cstar F) :
    cStar C.gradingSignature ((finrank ℂ W - xs.tail.sum)/2) (generator E) F.marked =
      if occurs C D x y (fun f ↦ Nontrivial (Output d t f)) then 1 else 0 := by
  refine global hx hy hc hc' hF hE ht.signed hu.signed hr hd h ?_ ?_
  · intro hn
    have hs := shape_of_fit hy hc' hE
    have he := even_defect hx hy hc hc' hF hE ht.signed hu.signed (by decide)
    rw [DualPart.momentDescent,he] at hs
    rw [signature_eq hx hc.nilpotent hF,cStar_coeff hc.sorted hu ht hs (shape_of_fit hx hc hF)]
    exact ite_eq_right hn
  rintro f hf rfl rfl
  have hD : D.d = -1 := (hr.dual hd).1
  have he : D.ε = 1 := (hr.dual hd).2
  exact proposition_9_4_cStar r hd hf hc (fun i ↦ (hc' i).le) h
    (by rw [hD,he,neg_neg]) hE hF v L ha hD hu ht

theorem global_dStar (hr : Realizes C .Dstar)
    (hu : MYD.Typed .Cstar E) (ht : MYD.Typed .Dstar F) :
    dStar xs ((finrank ℂ W - xs.tail.sum)/2) (generator E) F.marked =
      if occurs C D x y (fun f ↦ Nontrivial (Output d t f)) then 1 else 0 := by
  refine global hx hy hc hc' hF hE ht.signed hu.signed hr hd h ?_ ?_
  · intro hn
    have hs := shape_of_fit hy hc' hE
    have he := even_defect hx hy hc hc' hF hE ht.signed hu.signed (by decide)
    rw [DualPart.momentDescent,he] at hs
    have hp : Partition (BMSZ.Orbit.orthogonal .Dstar) xs := hc.partition hx.1 hr.2
    rw [dStar_coeff hp hu ht hs (shape_of_fit hx hc hF)]
    exact ite_eq_right hn
  rintro f hf rfl rfl
  have hD : D.d = 1 := (hr.dual hd).1
  have he : D.ε = -1 := (hr.dual hd).2
  exact proposition_9_4_dStar r hd hf hc (fun i ↦ (hc' i).le) h
    (by rw [hD,he]) hE hF v L ha hD hu ht

end BMSZ.ClassicalSpace.PolarOrbit.Graded

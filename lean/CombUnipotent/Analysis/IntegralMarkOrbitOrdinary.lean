import CombUnipotent.Analysis.IntegralMarkOrbitGlobal

/-! # Proposition 9.4 for fixed ordinary source and target real forms -/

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

variable (r : Reading s y E η χ) (hg : C.d = ordinaryGrade (ordinary γ)) (hε : C.ε = C.d)
  (ht : MYD.Typed (ordinary γ) F) (hu : MYD.Typed (ordinary γ).dual E)
  (v : Vacuum s t γ D.gradingSignature C.gradingSignature η ν) (ha : Admissible r γ)
include hd hx hy hc hc' h hE hF L hg hε ht hu v ha

theorem global_bd (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D) :
    bdCorrected γ C.gradingSignature.1 C.gradingSignature.2
      ((finrank ℂ W - xs.tail.sum)/2) (generator E) F.marked =
      if occurs C D x y (HasMark d t ν F) then 1 else 0 := by
  refine global hx hy hc hc' hF hE ht.signed hu.signed (Realizes.ordinary hg hε) hd h ?_ ?_
  · intro hn
    have hs := shape_of_fit hy hc' hE
    have he := even_defect hx hy hc hc' hF hE ht.signed hu.signed (by
      rcases ho with rfl|rfl|rfl <;> decide)
    rw [DualPart.momentDescent,he] at hs
    rw [signature_eq hx hc.nilpotent hF,bd_coeff ho hc.sorted hu ht hs (shape_of_fit hx hc hF)]
    exact ite_eq_right (fun hm ↦ hn hm.1)
  rintro f hf rfl rfl
  exact proposition_9_4_bd r hd hf hc (fun i ↦ (hc' i).le) h hg hε hE hF ht hu v L ha ho

theorem global_cm (ho : γ = .C ∨ γ = .M) :
    cm γ (γ.cmExponent (intPair D.gradingSignature)) (finrank ℂ W - xs.tail.sum)
      (diagonal xs) (generator E) F.marked =
      if occurs C D x y (HasMark d t ν F) then 1 else 0 := by
  refine global hx hy hc hc' hF hE ht.signed hu.signed (Realizes.ordinary hg hε) hd h ?_ ?_
  · intro hn
    rw [cm_coeff ho hc.sorted ht (shape_of_fit hy hc' hE) (shape_of_fit hx hc hF)]
    exact ite_eq_right (fun hm ↦ hn hm.1)
  rw [signature_eq hy hc'.nilpotent hE]
  rintro f hf rfl rfl
  exact proposition_9_4_cm r hd hf hc (fun i ↦ (hc' i).le) h hg hε hE hF ht hu v L ha ho

end BMSZ.ClassicalSpace.PolarOrbit.Graded

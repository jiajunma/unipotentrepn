import CombUnipotent.Analysis.IntegralMarkOutput

/-! # Reading the actual coinvariant coefficients -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}

open BMSZ.Orbit.SYD BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta _root_.ILS
variable {E F R : ILS} {γ : RootType} {n : ℕ} {a : ℂ} {j : ℤ}
variable {H G : Type*} [Group H] [Group G]
  {s : Cover G D} {t : Cover H C} {i : G} {k : H}
variable {η : G →* ℂ} {ν : H →* ℂ} {w z : Signs}
  {χ : G → ℂ} {y : Module.End ℂ W}
variable (r : Reading s (C.momentRight D f) E η χ)
  (v : Vacuum s t γ w z η ν)
  (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
  (hk : ker f = ker (C.momentLeft D f)) (hn : IsNilpotent (C.momentLeft D f))
  (hg : C.d = ordinaryGrade (ordinary γ))
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized

variable {M : Type*} [AddCommGroup M] [Module (Poly W) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly W) M] {u : G → M →+ M}
  {d : Polarized.Compatible s u}

omit [FiniteDimensional ℂ W] in
theorem action_partner {A : Type*} [AddCommGroup A] [Module ℂ A] [Module (Poly W) A]
    [Module (Poly V) A] {a : G → A → A} {b : TargetMove (Poly W) (Poly V) H a}
    {φ : A →ₗ[ℂ] ℂ} (d : Polarized.Compatible s u) (m : s.Matches t f i k)
    (hv : ∀ z, φ (b.move k (a i z)) = (t.vacuum k * s.vacuum i) * φ z) :
    (d.partner m hv).descended = actionAt d m := rfl

variable {xs : DualPart}
  (L : Line d (C.momentRight D f) χ) (hε : C.ε = C.d)
  (hE : Fits D (C.momentRight D f) E) (hF : Fits C (C.momentLeft D f) F)
  (ht : MYD.Typed (ordinary γ) F) (hu : MYD.Typed (ordinary γ).dual E)
  (hwt : DeletedWeight (f := f) r γ z)

include hd hf hk hn hg r v L hε hE hF ht hu hwt

theorem output_iff (hz : z = sig F.unmark) :
    HasMark d t ν F f ↔ Descends F.unmark E.unmark ∧ MYD.Theta.Compatible γ w E F := by
  rw [L.hasMark_iff hd hf hk,readAt_iff r v hd hf hk hn hg hε hE hF ht hu hz hwt]

open scoped Classical

theorem output_bd {m : ℕ} (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D) (hp : xs.SortedGE)
    (hs : HasShape E.unmark (DualPart.addFirst (2*m) xs.tail)) (hT : HasShape F.unmark xs)
    (hz : z = sig F.unmark) :
    bdCorrected γ z.1 z.2 m (generator E) F.marked =
      if HasMark d t ν F f then 1 else 0 := by
  have h : ¬ (γ = .C ∨ γ = .M) := by rcases ho with rfl|rfl|rfl <;> decide
  simp only [hz,bd_coeff ho hp hu ht hs hT,output_iff r v hd hf hk hn hg L hε hE hF ht hu hwt hz,
    MYD.Theta.Compatible,ite_eq_right h]

theorem output_cm {δ : ℕ} (hc : γ = .C ∨ γ = .M) (hp : xs.SortedGE)
    (hs : HasShape E.unmark (DualPart.addFirst δ xs.tail)) (hT : HasShape F.unmark xs)
    (hz : z = sig F.unmark) :
    cm γ (γ.cmExponent (intPair w)) δ (diagonal xs) (generator E) F.marked =
      if HasMark d t ν F f then 1 else 0 := by
  simp only [cm_coeff hc hp ht hs hT,output_iff r v hd hf hk hn hg L hε hE hF ht hu hwt hz,
    MYD.Theta.Compatible,ite_eq_left hc]

end BMSZ.ClassicalSpace.PolarOrbit

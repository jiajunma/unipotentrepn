import CombUnipotent.Analysis.IntegralMarkOrbitIncidence

/-! # Defect parity and the global geometric coefficient -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Graded
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}


open SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

variable {k : Kind} {xs : DualPart}

theorem even_pair {s : Signs} (h : RowOK k s) (hk : k ≠ .B ∧ k ≠ .D) :
    (s.1 + s.2) % 2 = 0 := by
  cases k <;> simp_all [RowOK,quaternionic,oddFree,bothEven] <;> omega

variable (hx : x ∈ C.p) (hy : y ∈ D.p) (hc : HasColumns x xs)
  (hc' : HasColumns y (DualPart.momentDescent xs (finrank ℂ W)))
  (hF : Fits C x F) (hE : Fits D y E)
  (ht : Typed k F.unmark) (hu : Typed k.dual E.unmark)

include hx hy hc hc' hF hE ht hu in
theorem even_defect (hk : k.dual ≠ .B ∧ k.dual ≠ .D) :
    finrank ℂ W - xs.tail.sum = 2*((finrank ℂ W - xs.tail.sum)/2) := by
  have ho := even_pair ht.tail.signature hk
  have hi := even_pair hu.signature hk
  have hw := D.gradingSignature_sum
  rw [signature_eq hy hc'.nilpotent hE] at hw
  have hh := sig_total F.unmark.tail
  have he := (diagram_columns hx hc.nilpotent hF 1).symm.trans (hc 1)
  rw [List.drop_one,List.drop_one,tail_cols] at he
  rw [he] at hh
  omega

omit [FiniteDimensional ℂ W] in
def occurs (C : ClassicalSpace V) (D : ClassicalSpace W)
    (x : Module.End ℂ V) (y : Module.End ℂ W) (test : (V →ₗ[ℂ] W) → Prop) :=
  ∃ f ∈ C.polarization D, C.momentLeft D f = x ∧ C.momentRight D f = y ∧ test f

open scoped Classical
include hx hy hc hc' hF hE ht hu in
theorem global (hr : Realizes C k) (hd : C.IsHoweDual D)
    (h : DualPart.RegularDescent xs (finrank ℂ W))
    {c : ℤ} {test : (V →ₗ[ℂ] W) → Prop}
    (h₀ : ¬Descends F.unmark E.unmark → c = 0)
    (h₁ : ∀ f ∈ C.polarization D, C.momentLeft D f = x → C.momentRight D f = y →
      c = if test f then 1 else 0) :
    c = if occurs C D x y test then 1 else 0 := by
  split
  · rename_i hm
    obtain ⟨f,hf,hl,hr',ht'⟩ := hm
    rw [h₁ f hf hl hr',ite_eq_left ht']
  rename_i hn
  by_cases hs : Descends F.unmark E.unmark
  · obtain ⟨f,hf,hl,hr'⟩ := (regular_incidence hr hd hx hy hc hc' h hF hE ht hu).mpr hs
    rw [h₁ f hf hl hr',ite_eq_right (fun h' ↦ hn ⟨f,hf,hl,hr',h'⟩)]
  exact h₀ hs

end BMSZ.ClassicalSpace.PolarOrbit.Graded

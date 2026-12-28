import CombUnipotent.Theory.WavefrontFibreSurjective

/-! # The index in Definition A.2 is the geometric degree over each real orbit -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}

variable (hp : Isotropic C P) {g : V ≃ₗ[ℂ] V}

theorem degree (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
    (hN : RealElement hp.adapted.space N) (hc : HasColumns N ys)
    (hx : X ∈ hp.realInductionSet N) (hg : Conjugate C C X T g)
    (ht : HasColumns X (induceComplex s (finrank ℂ P) ys)) :
    Nat.card (flags hp N T) = orbitIndex C X P := by
  let H := (fixSpace P).subgroupOf (realCentralizer C X)
  let f : realCentralizer C X ⧸ H → flags hp N T :=
    Quotient.lift (s := QuotientGroup.leftRel H) (flag hp hx hg)
      (fun a b h ↦ (flag_eq hp hx hg a b).mpr (QuotientGroup.leftRel_apply.mp h))
  have h : Function.Bijective f := by
    constructor
    · intro a b
      refine QuotientGroup.induction_on a fun x ↦ ?_
      refine QuotientGroup.induction_on b fun y ↦ ?_
      intro hxy
      exact QuotientGroup.eq.mpr ((flag_eq hp hx hg x y).mp hxy)
    · intro q
      obtain ⟨a,ha⟩ := flag_surjective hp hs hk hN hc hx hg ht q
      exact ⟨QuotientGroup.mk a,ha⟩
  exact Nat.card_congr (Equiv.ofBijective f h).symm

end BMSZ.Theory.WavefrontRow.Incidence

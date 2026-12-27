import CombUnipotent.Analysis.IntegralFockCommutation

/-! # Exact scalar criterion for linearizing the positive oscillator -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Canonical.Action
open Kernel

variable {G : Type*} [Group G] [TopologicalSpace G] {l : ℕ}
  (A : Canonical.Action G l)

/-- The only remaining data for the lift on one factor. -/
structure Split where
  z : G → Circle
  cont : Continuous z
  mul : ∀ g h, z (g*h) = z g * z h * A.phase g h

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

namespace Split
variable {A} (u : A.Split)

theorem one : u.z 1 = 1 := by
  have he := u.mul 1 1
  rw [one_mul,show A.phase 1 1 = 1 from A.multiplier.left 1,mul_one] at he
  exact mul_left_cancel (he.symm.trans (mul_one _).symm)

def oscillator : Oscillator G l :=
  A.linearize (MonoidHom.id _) continuous_id u.z u.cont u.one u.mul

theorem sym (g : G) (x : Point l) : (u.oscillator.atPoint g).sym x = (A.lift g).sym x := rfl

theorem op (g : G) (x : Model l) :
    (u.oscillator.atPoint g).op x = (u.z g : ℂ) • (A.lift g).op x := rfl

theorem vacuum {g : G} (hk : (A.lift g).UnitaryFrame) :
    (u.oscillator.atPoint g).op (Vacuum.vector l) = (u.z g : ℂ) • Vacuum.vector l := by
  rw [u.op,A.fixed g hk]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem ext_of_compact (u v : A.Split) (K : Subgroup G) (hd : Determines K)
    (e : ∀ k ∈ K, u.z k = v.z k) (g : G) : u.z g = v.z g := by
  let χ : G →* ℂ := {
    toFun b := (u.z b / v.z b : Circle)
    map_one' := by rw [e 1 K.one_mem,div_self',Circle.coe_one]
    map_mul' b c := by
      rw [u.mul,v.mul,mul_div_mul_right_eq_div,mul_div_mul_comm,Circle.coe_mul] }
  have he : χ g = 1 := hd χ (fun k hk ↦ by
    change (↑(u.z k / v.z k) : ℂ) = 1
    rw [e k hk,div_self',Circle.coe_one]) g
  exact div_eq_one.mp (Circle.ext he)

end Split

theorem extract (P : Oscillator G l) (h : ∀ g x, (P.atPoint g).sym x = (A.lift g).sym x) :
    ∃ u : A.Split, ∀ g x, (P.atPoint g).op x = (u.z g : ℂ) • (A.lift g).op x := by
  have e (g) : ∃ z : Circle, ∀ v, (P.atPoint g).op v = (z : ℂ) • (A.lift g).op v := by
    obtain ⟨z,hz,hz'⟩ := (P.atPoint g).projective (A.lift g) (h g)
    exact ⟨⟨z,by change z ∈ Metric.sphere (0 : ℂ) 1; simpa using hz⟩,hz'⟩
  choose z hz using e
  have mul (g b : G) : z (g*b) = z g * z b * A.phase g b := by
    apply A.phase_unique (g*b)
    intro v
    rw [← hz,P.mul,hz,hz,map_smul,A.phase_spec,smul_smul,smul_smul,Circle.coe_mul,
      Circle.coe_mul,mul_assoc]
  have cont : Continuous z := by
    apply continuous_induced_rng.mpr
    have e' (g) : (↑(z g) : ℂ) =
        pairing ((P.atPoint g).op (Vacuum.vector l)) ((A.lift g).op (Vacuum.vector l)) := by
      rw [hz,pairing_wave,map_smul,inner_smul_right,← pairing_wave,(A.lift g).iso,unit,mul_one]
    change Continuous fun g ↦ (↑(z g) : ℂ)
    simp only [e',pairing_wave]
    exact (wave_cont.comp (A.strong _)).inner (wave_cont.comp (P.strong _))
  exact ⟨⟨z,cont,mul⟩,hz⟩

end BMSZ.Analysis.Heisenberg.Canonical.Action

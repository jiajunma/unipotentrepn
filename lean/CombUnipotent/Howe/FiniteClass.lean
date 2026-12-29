import CombUnipotent.AC.Zeroth
import CombUnipotent.AC.MixedClass

/-!
# Two descriptions of the stabilizer class of an extended action

The restriction in the analytic reading goes through the full real
compact lift. The algebraic assignment permits mixed central actions.
On the prescribed extension the same ideal layers compute both classes.
-/

noncomputable section
namespace BMSZ.AC.Mixed
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V G K : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : Cover G Q} {xs : DualPart}
  {M : Type} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly V) M] {v : G → M →+ M}
  {ρ : K → G} {d : Compatible s v}

theorem compact_reading (hρ : Covers s ρ) (ha : d.Algebraic)
    (hv : Cycle.Valid s ρ xs (v ∘ ρ)) :
    (classes s xs).valid v ∧
      (classes s xs).value v =
        (Stabilizer.associated ((orbitRanks_placed Q xs).index s) hρ).value (v ∘ ρ) := by
  obtain ⟨hm,⟨n,hn⟩,_⟩ := Cycle.valid_iff.mp hv
  have hi : (AC.classes s xs).valid v :=
    Cycle.valid_iff.mpr ⟨hm,⟨n,hn⟩,v,rfl,d,ha⟩
  obtain ⟨h,e⟩ := matching ha hi
  refine ⟨h,e.trans ?_⟩
  let J := (orbitRanks_placed Q xs).index s
  let C := (Stabilizer.associated J hρ).via ρ
  have hc : C.valid v := hv
  have hp := preserve d xs
  change (AC.classes s xs).value v = C.value v
  rw [Associated.powers hi hp n hn,Associated.powers hc hp n hn]
  apply Finset.sum_congr rfl
  intro i _
  have : Module.Finite (Poly V) (power M (output Q xs) i) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  have hz := layer_killed M (output Q xs) i
  have hl := ha.layer hp i
  exact ((Stabilizer.reduced J).thin (covers_id s) hl
    (Associated.valid_layer hi hp i) hz).trans
    ((Stabilizer.reduced J).thin hρ hl (Associated.valid_layer hc hp i) hz).symm

end BMSZ.AC.Mixed

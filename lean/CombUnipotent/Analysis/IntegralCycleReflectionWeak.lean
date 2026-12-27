import CombUnipotent.Analysis.IntegralCycleReflectionFibre
import CombUnipotent.Analysis.IntegralCycleOrbitRanks
import CombUnipotent.Analysis.IntegralCompactThick

/-! # Weak cycles of the full stabilizer classes, including nilpotent thickenings -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
open Module BMSZ.Orbit BMSZ.Orbit.MYD BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS
open scoped Classical Fibres

universe u
variable {G V : Type} {K : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {xs : DualPart} {O : OrbitRanks V xs}
  {M : Type u} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly V) M] {v : G → M →+ M} {d : Compatible s v}
  {w : K → M →+ M} {ρ : K → G} {η : G →* ℂ}

def weak (s : PolarOrbit.Cover G C) (O : OrbitRanks V xs) :
    (full s O).K →ₗ[ℤ] SYD.Cycle :=
  (Finsupp.lmapDomain ℤ ℤ Subtype.val).comp (full s O).weak

theorem reflect {I : Type*} (r : Finset I) {X Y : I → (full s O).K}
    (h : ∀ i ∈ r, X i ≤ Y i)
    (he : ∑ i ∈ r, weak s O (X i) = ∑ i ∈ r, weak s O (Y i)) :
    ∀ i ∈ r, X i = Y i := by
  rw [← map_sum,← map_sum] at he
  apply (full s O).reflect_sum r h
  rw [← map_sum,← map_sum]
  exact Finsupp.mapDomain_injective (Subtype.val_injective (p := (· ∈ O.points))) he

variable [FiniteDimensional ℂ V] (J : Indexed s O) (hρ : Covers s ρ)

theorem weak_reduced [Module.Finite (Poly V) M] (hη : Normal s η)
    (ha : d.Algebraic) :
    weak s O ((reduced J).value d) = forget ((J.reduced hη).value d) := by
  change weak s O (∑ i : O.points, term d i) = forget (∑ i, J.term η d i)
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [J.term_forget hη ha,weak,LinearMap.comp_apply,weak_term ha,
    Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]

/-- The class in the orbitwise Grothendieck group for the compact action on a
bounded module. No choice of probe normalization enters its definition. -/
def associated : Associated.{u} (Poly V) K (full s O).K :=
  (reduced J).associated hρ

theorem weak_marked (hη : Normal s η) (hv : Valid s ρ xs w) :
    weak s O ((associated J hρ).value w) =
      forget (((J.reduced hη).associated hρ).value w) := by
  obtain ⟨hM,⟨m,hm⟩,v,rfl,d,hd⟩ := valid_iff.mp hv
  let A := ((associated J hρ).via ρ)
  let B := (((J.reduced hη).associated hρ).via ρ)
  have ha : A.valid v := hv
  have hb : B.valid v := hv
  have hs := preserve d xs
  change weak s O (A.value v) = forget (B.value v)
  rw [Associated.powers ha hs m hm,Associated.powers hb hs m hm,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro n _
  have : Module.Finite (Poly V) (power M (output C xs) n) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  have hz := layer_killed M (output C xs) n
  have hl := hd.layer hs n
  exact (congrArg (weak s O) ((reduced J).thin hρ hl (Associated.valid_layer ha hs n) hz)).trans
    ((weak_reduced J hη hl).trans (congrArg forget
      ((J.reduced hη).thin hρ hl (Associated.valid_layer hb hs n) hz)).symm)

theorem reads (hv : Valid s ρ xs w) :
    O.reads M (weak s O ((associated J hρ).value w)) := by
  let η : G →* ℂ :=
    { toFun := fun g ↦ s.vacuum g⁻¹
      map_one' := by rw [inv_one,map_one]
      map_mul' := fun g h ↦ by rw [mul_inv_rev,map_mul,mul_comm] }
  have hn : Normal s η := fun g _ ↦ congrArg s.vacuum (inv_inv g)
  rw [weak_marked J hρ hn hv]
  exact (J.forgets hn).reads hρ hv

/-- All the open orbits of the prescribed column shape, exactly once. -/
def canonical (xs : DualPart) (hρ : Covers s ρ) :
    Associated.{u} (Poly V) K (full s (orbitRanks C xs)).K :=
  associated ((orbitRanks_placed C xs).index s) hρ

theorem canonical_reads (hv : Valid s ρ xs w) :
    (orbitRanks C xs).reads M
      (weak s (orbitRanks C xs) ((canonical xs hρ).value w)) :=
  reads ((orbitRanks_placed C xs).index s) hρ hv

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer

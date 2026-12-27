import CombUnipotent.Analysis.IntegralCycleTwist

/-! # The twist identity on all powers of the orbit ideal -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open scoped Classical

universe u
variable {G K V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {xs : DualPart}
  {L M N : Type u}
  [AddCommGroup L] [Module (Poly V) L]
  [AddCommGroup M] [Module (Poly V) M]
  [AddCommGroup N] [Module (Poly V) N]
  {v : K → L →+ L} {w : K → M →+ M} {t : K → N →+ N}
  {u₀ : G → L →+ L} {u₁ : G → M →+ M} {u₂ : G → N →+ N}
  {ρ : K → G} {I : Ideal (Poly V)}
variable [Module ℂ L] [IsScalarTower ℂ (Poly V) L]
  [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  [Module ℂ N] [IsScalarTower ℂ (Poly V) N]
  {d₀ : Compatible s u₀} {d : Compatible s u₁} {d₂ : Compatible s u₂}
open BMSZ.Orbit.MYD _root_.ILS
variable {η : G →* ℂ} {O : OrbitRanks V xs}

open Characters _root_.ACResult

omit [FiniteDimensional ℂ V] [Group G] in
theorem layer_scale {u : G → M →+ M} {c : G → ℂ} (hs : Preserves u I)
    (ht : Preserves (scale c u) I) (n : ℕ) :
    ht.action n = scale c (hs.action n) := by
  funext g
  apply AddMonoidHom.ext
  intro y
  obtain ⟨m,rfl⟩ := (multiple (power M I n) I).mkQ_surjective y
  change _ = c g • hs.action n g _
  rw [ht.action_mk,hs.action_mk,← map_smul_of_tower]
  rfl

omit [FiniteDimensional ℂ V] in
theorem Reduced.congr (R : Reduced.{u} s xs MarkedCycle)
    {v w : G → M →+ M} (e : v = w) (f : Compatible s v) (g : Compatible s w) :
    R.value f = R.value g := by subst w; rfl

namespace Indexed
variable (J : Indexed s O) (hη : Normal s η) (hc : Covers s ρ)

theorem twist_layer (hd : C.d = 1) (he : C.ε = 1) (p q : ℕ) (ha : d.Algebraic)
    (hb : (((J.reduced hη).associated hc).via ρ).valid u₁)
    (hb' : (((J.reduced hη).associated hc).via ρ).valid (scale (character s p q) u₁))
    (hs : Preserves u₁ (output C xs)) (ht : Preserves (scale (character s p q) u₁) (output C xs))
    (n : ℕ) :
    (((J.reduced hη).associated hc).via ρ).value (ht.action n) =
      linearTwist ((-1)^p) ((-1)^q) ((((J.reduced hη).associated hc).via ρ).value (hs.action n)) := by
  let R : Reduced.{u} s xs MarkedCycle := J.reduced hη
  have hi := layer_killed M (output C xs) n
  have hl := ha.layer hs n
  have hl' := (algebraic ha p q).layer ht n
  have := (valid_iff.mp ((R.domain hc _).mp hb)).1
  have hh := R.thin hc hl (Associated.valid_layer hb hs n) hi
  refine (R.thin hc hl' (Associated.valid_layer hb' ht n) hi).trans ?_
  refine (R.congr (layer_scale hs ht n) _ (multiplied (d.layer hs n) _)).trans ?_
  exact (J.twist hη hd he (d.layer hs n) p q).trans
    (congrArg (linearTwist _ _) hh.symm)

theorem twist_value (hd : C.d = 1) (he : C.ε = 1) (p q : ℕ) (ha : d.Algebraic)
    (hb : (((J.reduced hη).associated hc).via ρ).valid u₁) :
    let Z := ((J.reduced hη).associated hc).via ρ
    Z.valid (scale (character s p q) u₁) ∧ Z.value (scale (character s p q) u₁) =
      linearTwist ((-1)^p) ((-1)^q) (Z.value u₁) := by
  dsimp only
  obtain ⟨hN,⟨r,hr⟩,_⟩ := valid_iff.mp (((J.reduced hη).domain hc _).mp hb)
  have hb' : (((J.reduced hη).associated hc).via ρ).valid (scale (character s p q) u₁) :=
    valid_iff.mpr ⟨hN,⟨r,hr⟩,_,rfl,_,algebraic ha p q⟩
  have hs := preserve d xs
  have ht := preserve (multiplied d (character s p q)) xs
  refine ⟨hb',?_⟩
  rw [Associated.powers hb' ht r hr,Associated.powers hb hs r hr,map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ J.twist_layer hη hc hd he p q ha hb hb' hs ht n

end Indexed

end BMSZ.Analysis.SectionTen.Moment.Cycle

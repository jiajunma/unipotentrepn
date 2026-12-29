import CombUnipotent.AC.FibreMove
import CombUnipotent.AC.CycleData
import CombUnipotent.AC.SliceModules

/-! # The ideal layers and comparison with the matching assignment -/

noncomputable section
namespace BMSZ.AC.Mixed
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : Cover G Q} {xs : DualPart}
  {L M N : Type} [AddCommGroup L] [Module (Poly V) L] [AddCommGroup M] [Module (Poly V) M]
  [AddCommGroup N] [Module (Poly V) N]
  {u : G → L →+ L} {v : G → M →+ M} {w : G → N →+ N}

variable [Module ℂ M] [IsScalarTower ℂ (Poly V) M] {d : Compatible s v}

/-- Positive additivity on all bounded equivariant modules over the
actual slice coordinate ring. The outer actions are forced by the maps. -/
theorem exact [Module.Finite (Poly V) M] (hr : Rational s (compactOp d))
    (h : OnSlice Q M) (hp : ∃ n, power M (output Q xs) n = ⊥)
    (e : Seq (S := Poly V) u v w) :
    let C := classes s xs
    C.valid u ∧ C.valid w ∧ C.value v = C.value u + C.value w :=
  (classes s xs).short e.j e.q e.inj e.onto e.exact e.left e.right (onSlice_valid d hr h hp)

/-- Any killing exponent may be used, including zero. -/
theorem layers (d : Compatible s v) (hv : (classes s xs).valid v)
    {m : ℕ} (hm : power M (output Q xs) m = ⊥) :
    (classes s xs).value v = ∑ i ∈ Finset.range m, reducedClass (d.layer (preserve d xs) i) xs := by
  rw [Associated.powers hv (preserve d xs) m hm]
  exact Finset.sum_congr rfl fun i _ ↦
    thin _ (Associated.valid_layer hv (preserve d xs) i) (layer_killed _ _ _)

theorem source_layers (d : Compatible s v)
    (hv : (classes s (DualPart.momentDescent xs (finrank ℂ V))).valid v)
    {m : ℕ} (hm : power M (input Q xs) m = ⊥) :
    (classes s (DualPart.momentDescent xs (finrank ℂ V))).value v = allLayers d xs m :=
  layers d hv hm

theorem matching (ha : d.Algebraic) (hv : (AC.classes s xs).valid v) :
    (classes s xs).valid v ∧ (classes s xs).value v = (AC.classes s xs).value v := by
  obtain ⟨hm,⟨n,hn⟩,_⟩ := Cycle.valid_iff.mp hv
  have hr := Joint.rational_of_algebraic ha
  have h : (classes s xs).valid v := domain_iff.mpr ⟨hm,⟨n,hn⟩,d,hr⟩
  refine ⟨h,?_⟩
  rw [layers d h hn,Associated.powers hv (preserve d xs) n hn]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  have : Module.Finite (Poly V) (power M (output Q xs) i) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  exact reducedClass_eq (ha.layer _ _) (Associated.valid_layer hv (preserve d xs) i)
    (layer_killed _ _ _)

end BMSZ.AC.Mixed

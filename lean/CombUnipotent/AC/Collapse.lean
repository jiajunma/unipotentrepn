import CombUnipotent.AC.Zeroth

/-! # Removing a thickening over the open orbit in JAMS Lemma 8.13 -/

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

variable [Module ℂ M] [IsScalarTower ℂ (Poly V) M]

theorem collapse (d : Compatible s v) (hv : (classes s xs).valid v)
    (h : Descends Q xs M) :
    (classes s xs).value v = (classes s xs).value ((preserve d xs).action 0) := by
  let p := preserve d xs
  obtain ⟨n,hn⟩ := ((domain s xs v).mp hv).2.1
  have hn' : power M (output Q xs) (n+1) = ⊥ :=
    le_bot_iff.mp ((power_le _ _ n).trans hn.le)
  have hz (i : ℕ) : (classes s xs).value (p.action (i+1)) = 0 := by
    rw [thin (d.layer p _) (Associated.valid_layer hv p _) (layer_killed _ _ _)]
    apply reduced_zero
    intro j
    exact h.vanish (((orbitRanks_placed Q xs).index s).slice j)
      ((orbitRanks Q xs).column j j.prop) i
  rw [Associated.powers hv p (n+1) hn',Finset.sum_range_succ',
    Finset.sum_eq_zero (fun i _ ↦ hz i),zero_add]

/-- The first class equals the ordinary fibre sum, even before one
identifies the zeroth layer with the actual quotient. -/
theorem ordinary (d : Compatible s v) (hv : (classes s xs).valid v)
    (h : Descends Q xs M) : (classes s xs).value v = reducedClass d xs := by
  let p := preserve d xs
  rw [collapse d hv h,thin (d.layer p _) (Associated.valid_layer hv p _) (layer_killed _ _ _)]
  exact first_fibres d p

/-- Lemma 8.13, with the quotient by the actual ideal multiple.
The central element may act with both eigenvalues. -/
theorem lemma_8_13 [Module.Finite (Poly V) M] (d : Compatible s v)
    (hr : Rational s (compactOp d)) (hs : OnSlice Q M)
    (hp : ∃ n, power M (output Q xs) n = ⊥) (h : Descends Q xs M) :
    let hm := domain_stable (onSlice_valid d hr hs hp)
    (classes s xs).valid v ∧ (classes s xs).valid hm.modulo ∧
    (classes s xs).value v = (classes s xs).value hm.modulo := by
  have hv : (classes s xs).valid v := onSlice_valid d hr hs hp
  obtain ⟨hq,he⟩ := reduction hv (preserve d xs)
  exact ⟨hv,hq,(collapse d hv h).trans he⟩

end BMSZ.AC.Mixed

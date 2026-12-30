import CombUnipotent.Theory.JAMSMinorCharacter

/-! # Transfer of the shifted minor relations to the given action -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ BMSZ.Theory BMSZ.Orbit
open BMSZ.Theory.Paper.JAMS
open BMSZ.Theory.Paper.JAMS.Quadratic
open UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem initial_le_minimal (m : ℕ) :
    initialIdeal m ≤ TypeAPacket.maximal (Family.duflo Family.linear (m + 1)) (Family.linearChar
      (m + 1) (linearValues [m, 1])) := by
  have hχ : Family.linearChar (m + 1) (singletonFirst m) = Family.linearChar (m + 1) (linearValues [m, 1]) :=
    (Family.linearChar_eq_iff (m + 1) (singletonFirst m) (linearValues [m, 1])).mpr
      (positions_of_perm (singleton_perm m) (singleton_length m))
  rw [← hχ]
  exact initial_maximal_of_over (initial_over_singleton m)

theorem killed_initial {m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V] {d :
    Family.linear.U (m + 1) →ₐ[ℂ] Module.End ℂ V} (hd : Family.Killed (linearValues [m, 1]) d) {u :
    Family.linear.U (m + 1)} (hu : u ∈ initialIdeal m) :
    d u = 0 := by
  have hlen : (linearValues [m, 1]).length = m + 1 :=
    (singleton_perm m).length_eq.symm.trans (singleton_length m)
  have hχ : Family.linearChar (m + 1) (singletonFirst m) =
      Family.linearChar (m + 1) (linearValues [m, 1]) :=
    (Family.linearChar_eq_iff _ _ _).mpr
      (positions_of_perm (singleton_perm m) (singleton_length m))
  refine killed_initial_of_le hlen hd ?_ hu
  rw [← hχ]
  exact initial_maximal_of_over (initial_over_singleton m)

theorem killed_minor {n : ℕ} (hn : 2 ≤ n) {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ V} (hd : Family.Killed (linearValues [n-1, 1]) d) :
    Minors (unshift (fun i j ↦ d (generator i j))) := by
  cases n with
  | zero => omega
  | succ m =>
    change Family.Killed (linearValues [m, 1]) d at hd
    have hlen : (linearValues [m, 1]).length = m + 1 :=
      (singleton_perm m).length_eq.symm.trans (singleton_length m)
    have hχ : Family.linearChar (m + 1) (singletonFirst m) =
        Family.linearChar (m + 1) (linearValues [m, 1]) :=
      (Family.linearChar_eq_iff _ _ _).mpr
        (positions_of_perm (singleton_perm m) (singleton_length m))
    apply (minor_relations_iff (d := d)).mpr
    intro i j k l
    refine killed_initial_of_le hlen hd ?_ (minor_mem_initial i j k l)
    rw [← hχ]
    exact initial_maximal_of_over (initial_over_singleton m)

theorem killed_shifted_trace {n : ℕ} (hn : 2 ≤ n) {V : Type} [AddCommGroup V] [Module ℂ V] {d :
    Family.linear.U n →ₐ[ℂ] Module.End ℂ V} (hd : Family.Killed (linearValues [n-1, 1]) d) :
    (∑ i : Fin n, unshift (fun i j ↦ d (generator i j)) i i) = (-(n : ℂ) / 2) • (1 : Module.End
      ℂ V) := by
  exact minor_shifted_trace (Highest.diagonal_zero (minor_parameter_sum hn).1 hd)

theorem minor_scalar_negative {n : ℕ} (hn : 2 ≤ n) :
    (scalar n (linearValues [n-1, 1])).re < 0 := by
  obtain ⟨hs, hp⟩ := minor_parameter_sum hn
  exact Highest.scalar_negative hs hp (by simp)

theorem singleton_character (m : ℕ) :
    Family.linearChar (m + 1) (singletonFirst m) = Family.linearChar (m + 1) (linearValues [m,
      1]) := by
  exact (Family.linearChar_eq_iff _ _ _).mpr (positions_of_perm (singleton_perm m) (singleton_length m))

theorem singleton_kernel (m : ℕ) :
    Family.linear.kernel (m + 1) (singletonFirst m) = Family.linear.kernel (m + 1) (linearValues
      [m, 1]) := by
  have hlen : (linearValues [m, 1]).length = m + 1 :=
    (singleton_perm m).length_eq.symm.trans (singleton_length m)
  apply (Family.linear_kernel_eq_iff (singleton_length m) hlen).mpr
  exact positions_of_perm (singleton_perm m) (singleton_length m)

theorem singleton_killed_iff {m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V] {d :
    Family.linear.U (m + 1) →ₐ[ℂ] Module.End ℂ V} :
    Family.Killed (singletonFirst m) d ↔ Family.Killed (linearValues [m, 1]) d := by
  have hlen : (linearValues [m, 1]).length = m + 1 :=
    (singleton_perm m).length_eq.symm.trans (singleton_length m)
  have hχ : Family.linearChar (m + 1) (singletonFirst m) =
      Family.linearChar (m + 1) (linearValues [m, 1]) :=
    (Family.linearChar_eq_iff _ _ _).mpr
      (positions_of_perm (singleton_perm m) (singleton_length m))
  rw [Family.linear_killed_iff (singleton_length m) d,
    Family.linear_killed_iff hlen d, hχ]

end BMSZ.Theory.Paper.JAMS.Minimal

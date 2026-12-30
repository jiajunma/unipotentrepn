import CombUnipotent.Theory.JAMSMinorStrings
import CombUnipotent.Theory.JAMSMinorCenter
import CombUnipotent.Theory.JAMSMinorProducts

/-! # The central character with the singleton placed first -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ BMSZ.Theory BMSZ.Orbit
open BMSZ.Theory.Paper.JAMS
open BMSZ.Theory.Paper.JAMS.Quadratic
open UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem initial_center_iff {m : ℕ} (z : Subalgebra.center ℂ (Family.linear.U (m + 1))) :
    z.val ∈ initialIdeal m ↔ Family.linearChar (m + 1) (singletonFirst m) z = 0 := by
  constructor
  · exact initial_center_reflects z
  · intro hz
    apply (initial_center_mem z).mpr
    exact initial_verma (initial_verma_kernel z hz)

theorem initial_cyclic_character {m : ℕ} (z : Subalgebra.center ℂ (Family.linear.U (m + 1))) (a :
    Family.linear.U (m + 1)) :
    monomialAction (m + 1) z.val (monomialAction (m + 1) a (initialVector m)) =
      Family.linearChar (m + 1) (singletonFirst m) z • (monomialAction (m + 1) a (initialVector
      m)) := by rw [initial_center_cyclic z a, initial_center z, map_smul]

theorem initial_over_character {m : ℕ} {χ : TypeAPacket.Character (Family.linear.U (m + 1))} :
    TypeAPacket.Over χ (initialIdeal m) ↔ χ = Family.linearChar (m + 1) (singletonFirst m) := by
  constructor
  · intro ho
    apply AlgHom.ext
    intro z
    let w := z - algebraMap ℂ (Subalgebra.center ℂ (Family.linear.U (m + 1))) (χ z)
    have hw : χ w = 0 := by
      unfold w
      rw [map_sub, χ.commutes]
      simp
    have h0 := initial_center_reflects w (ho w hw)
    unfold w at h0
    rw [map_sub, AlgHom.commutes] at h0
    simpa using (sub_eq_zero.mp h0).symm
  · intro e
    subst χ
    intro z hz
    apply (initial_center_mem z).mpr
    exact initial_verma (initial_verma_kernel z hz)

theorem initial_over_singleton (m : ℕ) :
    TypeAPacket.Over (Family.linearChar (m + 1) (singletonFirst m)) (initialIdeal m) := by
  intro z hz
  apply (initial_center_mem z).mpr
  rw [initial_center z, hz, zero_smul]

theorem minor_relations_iff {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {d : Family.linear.U n
    →ₐ[ℂ] Module.End ℂ V} :
    Minors (unshift (fun i j ↦ d (generator i j))) ↔ ∀ i j k l, d (minorRelation i j k l) = 0 := by
  constructor
  · intro h i j k l
    exact (minor_image_iff (d := d) i j k l).mpr (h i j k l)
  · intro h i j k l
    exact (minor_image_iff (d := d) i j k l).mp (h i j k l)

theorem minor_relations_vectors {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {d :
    Family.linear.U n →ₐ[ℂ] Module.End ℂ V} :
    Minors (unshift (fun i j ↦ d (generator i j))) ↔ ∀ i j k l : Fin n, let T := unshift (fun i
      j ↦ d (generator i j)); ∀ x : V, T i j (T k l x) - T i l (T k j x) = (if j = k then T i l
      x else 0) - (if l = k then T i j x else 0) := by
  constructor
  · intro h i j k l
    exact (minor_vectors_iff (d := d) i j k l).mp (h i j k l)
  · intro h i j k l
    exact (minor_vectors_iff (d := d) i j k l).mpr (h i j k l)

theorem positions_of_perm {n : ℕ} {l k : List ℤ} (h : l.Perm k) (hl : l.length = n) :
    ∃ g : Equiv.Perm (Fin n), ∀ i : Fin n, l.getD (g i).val 0 = k.getD i.val 0 := by
  induction h generalizing n with
  | nil =>
      subst n
      exact ⟨1, fun i => rfl⟩
  | cons x h ih =>
      subst n
      apply positions_cons x
      exact ih rfl
  | swap x y l =>
      subst n
      exact positions_swap y x l
  | trans h h' ih ih' =>
      apply positions_trans (ih hl)
      exact ih' (h.length_eq.symm.trans hl)

theorem singleton_nonzero_count {m : ℕ} {x : ℤ} (hx : x ≠ 0) :
    Multiset.count x (↑(linearValues [m, 1]) : Multiset ℤ) = if x ∈ UnitaryLift.row m then 1
      else 0 := by
  rw [Family.linearValues_multiset, singleton_parameter, Multiset.count_add]
  by_cases h : x ∈ UnitaryLift.row m
  · have hcx : Multiset.count x (UnitaryLift.row m) = 1 :=
      Multiset.count_eq_one_of_mem (long_row_nodup m) h
    have hz : x ∉ ({0} : Multiset ℤ) := by
      simpa only [Multiset.mem_singleton] using hx
    have hcz : Multiset.count x ({0} : Multiset ℤ) = 0 :=
      Multiset.count_eq_zero_of_notMem hz
    rw [hcx, hcz]
    simp [h]
  · have hcx : Multiset.count x (UnitaryLift.row m) = 0 :=
      Multiset.count_eq_zero_of_notMem h
    have hz : x ∉ ({0} : Multiset ℤ) := by
      simpa only [Multiset.mem_singleton] using hx
    have hcz : Multiset.count x ({0} : Multiset ℤ) = 0 :=
      Multiset.count_eq_zero_of_notMem hz
    rw [hcx, hcz]
    simp [h]

theorem singleton_perm (m : ℕ) :
    (singletonFirst m).Perm (linearValues [m, 1]) := by
  apply Multiset.coe_eq_coe.mp
  rw [singleton_multiset, Family.linearValues_multiset, singleton_parameter]

theorem singleton_zero_count (m : ℕ) :
    Multiset.count (0 : ℤ) (↑(linearValues [m, 1]) : Multiset ℤ) = if m % 2 = 1 then 2 else 1 := by
  rw [Family.linearValues_multiset, singleton_parameter, Multiset.count_add]
  by_cases h : m % 2 = 1
  · have he := Multiset.count_eq_one_of_mem (long_row_nodup m) ((long_row_zero m).mpr h)
    simp [he, h]
  · have he := Multiset.count_eq_zero_of_notMem (mt (long_row_zero m).mp h)
    simp [he, h]

end BMSZ.Theory.Paper.JAMS.Minimal

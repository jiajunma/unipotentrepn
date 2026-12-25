import CombUnipotent.Construction.Reduction

/-! # The two SO packets over a very even diagram -/

namespace BMSZ.Construction
open DualPart Orbit Counting

variable {xs : DualPart} {z : Signs} {O S H R T : Type}

/-- Without an isotropic space, emptiness on a single orientation
already suffices to exclude the full O packet. -/
theorem no_oriented [Finite S] (h : DualOrbit xs (root .D)) (hn : ¬Fits xs .D z)
    {c : Clifford O S} (d : c.Oriented)
    (hb : Nat.card {y // d.first y} = Nat.card (Pieri.Indices h z .I)) :
    IsEmpty O := by
  have hs := thm_2_20_empty h (mt (relevant_I _ _ _).mp hn)
    (hb.trans (Nat.card_congr (Pieri.prop_8_6 h z .I)))
  exact ⟨fun x ↦ hs.false (d.exists_first x).choose⟩

/-- For D* the complex O orbit has two constituents, but exactly
one contributes. Both counts are supplied before painting, as paths. -/
theorem thm_2_3_star [Finite S] [Finite T] [Finite H] [Finite R]
    (h : DualOrbit xs (root .Dstar)) (hz : Form xs .Dstar z)
    (he : Exceptional xs .Dstar)
    {ind : H × R → S} (a : Factorization h z ind)
    (hb : Nat.card T = Nat.card (Pieri.Indices h z .II)) :
    IsEmpty T ∧ Function.Bijective (fun t ↦ (Sum.inl (ind t) : S ⊕ T)) ∧
      Nat.card (S ⊕ T) = count xs .Dstar z := by
  have hi := (unique_relevant (i := .I) h hz he).mpr rfl
  have hn := mt (unique_relevant (i := .II) h hz he).mp (by decide)
  have ht := thm_2_20_empty h hn (hb.trans (Nat.card_congr (Pieri.prop_8_6 h z .II)))
  obtain ⟨h₁,h₂⟩ := thm_2_3_single a hi.1 rfl
  refine ⟨ht,Clifford.thm_2_3_bad_star h₁,?_⟩
  simp [Nat.card_sum,h₂]

/-- These predicates exhaust the cases, including the trivial group. -/
theorem twists_iff (xs : DualPart) :
    twists (good xs .D) .D = 2 ↔ ∃ k ∈ xs, k%2 = 1 := by
  have he : (∀ x ∈ xs, x%2 = 0) ↔ good xs .D = [] := very_even_good_empty
  simp [twists,← he]

/-- In the pure bad-parity case a relevant D form has p = q = n_b. -/
theorem split_D (h : DualOrbit xs (root .D)) (hz : Form xs .D z) (he : ∀ k ∈ xs, k%2 = 0) :
    Fits xs .D z ↔ z = (nb xs .D,nb xs .D) := by
  have hd := form_split h hz
  have hg : good xs .D = [] := very_even_good_empty.mp he
  rw [hg,show orbitDim [] (root .D) = 0 from rfl] at hd
  rw [Fits,Prod.ext_iff]
  dsimp only
  omega

end BMSZ.Construction

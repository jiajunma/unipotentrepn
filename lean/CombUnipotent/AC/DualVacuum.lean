import CombUnipotent.AC.MixedClass

/-! # Changing the vacuum coordinate on the target cover -/

noncomputable section
namespace BMSZ.AC.Commutative
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : Cover G Q} {xs : DualPart}
  {L M N : Type} [AddCommGroup L] [Module (Poly V) L] [AddCommGroup M] [Module (Poly V) M]
  [AddCommGroup N] [Module (Poly V) N]
  {u : G → L →+ L} {v : G → M →+ M} {w : G → N →+ N}

variable {X : Type} [AddCommGroup X] [Module ℂ X] {k : G → Module.End ℂ X}

/-- Inverting the vacuum changes the two-coefficient expansion, but
leaves the underlying representation and its regularity unchanged. -/
theorem rational_dual (hs : ClassicalCover s) (hr : Rational s k) : Rational (dualCover s) k := by
  obtain ⟨p,hp⟩ := hs.square
  have hsq : MatrixMap s (fun g ↦ s.vacuum g ^ 2) := Joint.polynomial_matrix p hp
  intro x
  obtain ⟨A,B,hA,hB,he⟩ := hr x
  have ha : MatrixMap s (fun g ↦ A (Infinitesimal.point (s.rep g).toLinearMap)) :=
    ⟨A,hA,fun _ ↦ rfl⟩
  obtain ⟨C,hC,hc⟩ := hsq.inv.smul ha
  refine ⟨C,B,hC,hB,fun g ↦ ?_⟩
  let z := Infinitesimal.point (s.rep g).toLinearMap
  change s.vacuum g⁻¹ • k g x = C z + s.vacuum g⁻¹ • B z
  have h : s.vacuum g⁻¹ ^ 2 • (s.vacuum g • k g x) =
      s.vacuum g⁻¹ ^ 2 • (A z + s.vacuum g • B z) := congrArg _ (he g)
  have e : s.vacuum g⁻¹ ^ 2 * s.vacuum g = s.vacuum g⁻¹ := by
    rw [sq,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]
  rw [smul_add,← mul_smul,← mul_smul,e] at h
  rw [hc]
  exact h

theorem valid_dual (hs : ClassicalCover s) (h : (Mixed.classes s xs).valid v) :
    (Mixed.classes (dualCover s) xs).valid v := by
  let _ := Module.compHom M (algebraMap ℂ (Poly V))
  let _ := IsScalarTower.of_compHom ℂ (Poly V) M
  obtain ⟨hn,hp,d,hr⟩ := Mixed.domain_iff.mp h
  have d' : Compatible (dualCover s) v := ⟨d.one,d.mul,d.linear,d.semi⟩
  exact Mixed.domain_iff.mpr ⟨hn,hp,d',rational_dual hs hr⟩

/-- Independence on the target with its inverse vacuum coordinate.
The good filtrations are for the original complex compact action. -/
theorem independent_dual (hs : ClassicalCover s) (M : HC s X)
    {F T : Layers V X} (hF : Good F M.K) (hT : Good T M.K)
    (ha : ∀ u, F.act u = M.D (HC.direction Q u))
    (hb : ∀ u, T.act u = M.D (HC.direction Q u))
    (hp : ∃ m, power F.Gr (output Q xs) m = ⊥) :
    let E := Mixed.classes (dualCover s) xs
    (∃ n, power T.Gr (output Q xs) n = ⊥) ∧ E.valid hT.graded ∧
      E.value hF.graded = E.value hT.graded := by
  obtain ⟨hq,hv,hw,_⟩ := Mixed.independent M hF hT ha hb hp
  have h : F.act = T.act := funext fun u ↦ (ha u).trans (hb u).symm
  exact ⟨hq,valid_dual hs hw,
    Good.value_eq h hF hT _ (valid_dual hs hv) (valid_dual hs hw)⟩

end BMSZ.AC.Commutative

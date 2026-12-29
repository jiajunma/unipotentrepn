import CombUnipotent.Homogeneous.DeterminantDatum

/-! # The determinant operation on the matrix and covered stabilizers -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}
  {O : OrbitRanks V xs} {b : Analysis.Kind} {η : G →* ℂ}
  [FiniteDimensional ℂ V] (hs : AC.ClassicalCover s) (hb : Realizes C b)

open Orbit.MYD _root_.ILS Characters Graded.Levi

variable {x : Module.End ℂ V} (hd : C.d = 1) (he : C.ε = 1)
  (p q : ℕ)

theorem twistDatum_matrix (e : Cycle.Datum s x) (g : isotropy C x) :
    (twistDatum hd p q e).twist g = e.twist g * signFactor C x p q g := by
  obtain ⟨g,hg,hx⟩ := g
  obtain ⟨i,rfl⟩ := s.onto _ hg
  have h := congrArg (s.vacuum i * ·) (twistDatum_action hd p q e hx)
  dsimp only [Cycle.Datum.action] at h
  rw [← mul_assoc,unvacuum_at _ hx,unvacuum_at _ hx] at h
  exact h

theorem twistDatum_twice (e : Cycle.Datum s x) :
    twistDatum hd p q (twistDatum hd p q e) = e := by
  apply Cycle.Datum.ext
  apply MonoidHom.ext
  intro g
  rw [twistDatum_matrix,twistDatum_matrix,mul_assoc,← sq,signFactor_square hd,mul_one]

theorem twistDatum_det (e : Cycle.Datum s x) {i : G} (hi : Central C x (s.rep i)) :
    (twistDatum hd 1 1 e).action i = e.action i * LinearMap.det (s.rep i).toLinearMap := by
  rw [twistDatum_action hd 1 1 e hi,character_det]

theorem twistBundle_action {i : O.points} (e : Cycle.Datum s (O.matrix i))
    (g : Stabilizer.groupAt s O i) (v : (orbitLine hs (twistDatum hd p q e)).space) :
    (orbitLine hs (twistDatum hd p q e)).action.act g.val
        (orbitLine hs (twistDatum hd p q e)).basepoint v =
      (e.action g.val * Characters.character s p q g.val) • v := by
  rw [orbitLine_action,twistDatum_action hd p q e (Stabilizer.central_at g)]

end BMSZ.Homogeneous

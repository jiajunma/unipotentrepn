"""Regression tests for reviewed hints on the project library backend."""
import hashlib
import re
import unittest

from kimi_guidance import guided, LIMIT


def request(**changes):
    data = dict(module="CombUnipotent.AC.SeedMatch", role="proof", provider="kimi",
                library_fragment=True, goal="immutable", prompt="Given α, prove the claim.",
                kimi_attempt=3, previous_attempt="prior")
    data.update(changes)
    return data


class GuidanceTests(unittest.TestCase):
    def setUp(self):
        self.filter = re.compile("unreviewed")

    def test_power_column_range_is_evaluated_before_rewriting(self):
        req = request(module="CombUnipotent.JInduction.JPowerImage",
                      prompt="Set.range (fun x => powerColumn d i q (D x))")
        before = req.copy()
        got = guided(req, self.filter)
        self.assertEqual(before, req)
        self.assertIn("applied_function", got["guidance"])
        self.assertIn("change", got["prompt"])
        for patch in (dict(role="statement"), dict(module="CombUnipotent.Other"),
                      dict(prompt="powerColumn d i q T"), dict(prompt="Set.range (fun x => f x)")):
            self.assertNotIn("applied_function", guided(dict(req, **patch), self.filter)["guidance"])

    def test_perturbation_inequality_diagnostics(self):
        req = request(module="CombUnipotent.Unitary.UFRayleighSize",
                      prompt="rayleighStep D t v, 1 / 2 ≤ ‖v + t • D v‖ via norm_sub_le")
        before = req.copy()
        got = guided(req, self.filter)
        self.assertEqual(before, req)
        self.assertTrue(got["prompt"].endswith(req["prompt"]))
        for hint in ("add_le_add h le_rfl", "add_le_add le_rfl h", "separate vector equality"):
            self.assertIn(hint, got["prompt"])
        for patch in (dict(role="statement"), dict(module="CombUnipotent.Other"),
                      dict(prompt="rayleighStep D t v"), dict(prompt="D v = v")):
            for rule in ("ordered_add", "step_norm"):
                self.assertNotIn(rule, guided(dict(req, **patch), self.filter)["guidance"])
        self.assertIn("ordered_add", guided(dict(req, prompt="a + c ≤ b + c"), self.filter)["guidance"])

    def test_kernel_and_fixed_column_diagnostics(self):
        pairs = "CombUnipotent.JInduction.JFibreLeft"
        tests = "CombUnipotent.Unitary.UFCommonInter"
        cases = [
            (pairs, "r : MonoidAlgebra ℂ G", "typed_quantifiers", "∀ (s : ℂ) (r :"),
            (pairs, "LinearMap.ker Q and D.mkQ", "kernel_value", "map_sub"),
            (pairs, "LinearMap.ker M and Set.range", "kernel_value", "LinearMap.mem_ker.mpr"),
            (tests, "compactTestNorm_smul", "compact_scalars", "CompleteSpace V"),
            (tests, "matrixColumnAction hilbertRead", "fixed_column", "try exact"),
        ]
        for module, prompt, name, hint in cases:
            with self.subTest(name=name):
                req = request(module=module, prompt=prompt)
                before = req.copy()
                got = guided(req, self.filter)
                self.assertEqual(before, req)
                self.assertIn(name, got["guidance"])
                self.assertIn(hint, got["prompt"])
                self.assertTrue(got["prompt"].endswith(prompt))
                for patch in (dict(role="statement"), dict(module="CombUnipotent.Other"),
                              dict(prompt="LinearMap.ker Q"), dict(prompt="hilbertRead")):
                    self.assertNotIn(name, guided(dict(req, **patch), self.filter)["guidance"])

    def test_matrix_subspace_borel_addition(self):
        for ty in ("MeasurableAdd₂", "SecondCountableTopology"):
            req = request(module="CombUnipotent.LeviExtension.InducedImageAdd",
                          prompt=f"X : Submodule ℝ (Matrix κ κ ℂ), {ty} X")
            before = req.copy()
            got = guided(req, self.filter)
            self.assertEqual(before, req)
            self.assertIn("matrix_borel", got["guidance"])
            self.assertIn("SecondCountableTopology (κ → κ → ℂ)", got["prompt"])
            self.assertIn("inferInstanceAs (SecondCountableTopology ↥(X : Set (Matrix κ κ ℂ)))",
                          got["prompt"])
            self.assertTrue(got["prompt"].endswith(req["prompt"]))
            for patch in (dict(role="statement"), dict(module="CombUnipotent.LeviExtension.Other"),
                          dict(prompt=f"{ty} X"), dict(prompt="Matrix κ κ ℂ")):
                self.assertNotIn("matrix_borel", guided(dict(req, **patch), self.filter)["guidance"])

    def test_basal_stability_and_support(self):
        for key, prompt, needle in (
            ("basal_stability", "Z.doubleSpan P c lam u, double_left", "both_preserve"),
            ("basal_stability", "Preserves σ (Z.doubleSpan P c lam u)", "VermaNumbers"),
            ("basal_disjoint", "Disjoint (basal b S) (basal b T)", "disjoint_span_image"),
            ("basal_space", "Coh (P.system c.χ lam) and basal b S", "(b := b) (S := S)"),
        ):
            req = request(module="CombUnipotent.JInduction.JBasalMap", prompt=prompt)
            before = req.copy()
            got = guided(req, self.filter)
            self.assertEqual(before, req)
            self.assertIn(key, got["guidance"])
            self.assertIn(needle, got["prompt"])
            self.assertTrue(got["prompt"].endswith(prompt))
            for patch in (dict(role="statement"), dict(module="CombUnipotent.Unitary.UFIndex"),
                          dict(prompt="doubleSpan"), dict(prompt="Disjoint A B"),
                          dict(prompt="Preserves σ S"), dict(prompt="basal b S")):
                self.assertNotIn(key, guided(dict(req, **patch), self.filter)["guidance"])

    def test_frequency_limits_keep_the_bound_and_cast(self):
        for key, prompt, needle in (
            ("word_squeeze", "squeeze_zero_norm", "typed limit hlim"),
            ("word_cast", "Complex.ofReal ∘ h, Tendsto, ^ r", "Function.comp_apply"),
        ):
            req = request(module="CombUnipotent.Unitary.UFWordLimit", prompt=prompt)
            before = req.copy()
            got = guided(req, self.filter)
            self.assertEqual(before, req)
            self.assertIn(key, got["guidance"])
            self.assertIn(needle, got["prompt"])
            self.assertTrue(got["prompt"].endswith(prompt))
            for change in (dict(role="statement"), dict(module="CombUnipotent.JInduction.JOcc"),
                           dict(prompt="Complex.ofReal"), dict(prompt="Tendsto h")):
                self.assertNotIn(key, guided(dict(req, **change), self.filter)["guidance"])

    def test_span_hints_require_the_relevant_space(self):
        for text in ("Submodule.span ℂ C", "S : Subrepresentation P", "Preserves w U",
                     "Coh (P.system c.χ lam)", "basal b X"):
            req = request(module="CombUnipotent.JInduction.JBasalStrict", prompt=text)
            self.assertFalse({"span_steps", "basal_space"} & set(guided(req, self.filter)["guidance"]))

    def test_column_and_chart_hints_are_local_to_the_proof(self):
        for mod, text, key, detail in (
            ("JInduction.JDoubleSpan", "S : Subrepresentation P, h : a ∈ Submodule.span ℂ C",
             "span_steps", "induction h using Submodule.span_induction"),
            ("JInduction.JBasalStrict", "Coh (P.system c.χ lam), Preserves w U",
             "basal_space", "(E := Coh (P.system c.χ lam))"),
            ("JInduction.JPathKill", "x ∈ rankColumn P v", "column_membership", "x ∈ S.toSubmodule"),
            ("LeviExtension.InducedCoverLaw", "Continuous f, radicalCorrection",
             "chart_composition", "Function.comp_def"),
        ):
            req = request(module="CombUnipotent." + mod, prompt=text)
            got = guided(req, self.filter)
            self.assertIn(key, got["guidance"])
            self.assertIn(detail, got["prompt"])
            self.assertTrue(got["prompt"].endswith(text))
            for patch in (dict(role="statement"), dict(prompt="Continuous f"),
                          dict(module="CombUnipotent.Unitary.UFTest")):
                self.assertNotIn(key, guided(dict(req, **patch), self.filter)["guidance"])

    def test_typed_real_multiplier_for_matrix_continuity(self):
        req = request(module="CombUnipotent.LeviExtension.InducedGradeField",
                      prompt="Continuous (fun p => radicalBracket p.1 p.2)")
        got = guided(req, self.filter)
        self.assertIn("fixed_real_scalar", got["guidance"])
        self.assertIn(".const_smul ((2 : ℝ)⁻¹)", got["prompt"])
        self.assertTrue(got["prompt"].endswith(req["prompt"]))
        for patch in (dict(role="statement"), dict(module="CombUnipotent.LeviExtension.Other"),
                      dict(prompt="Continuous f"), dict(prompt="radicalBracket")):
            self.assertNotIn("fixed_real_scalar", guided(dict(req, **patch), self.filter)["guidance"])

    def test_scaled_operators_and_projection_membership(self):
        for prompt in ("(c⁻¹ • L) w", "ContinuousLinearMap.smul_apply", "starProjection_apply_mem"):
            req = request(module="CombUnipotent.Unitary.UFMassCancel", prompt=prompt)
            before = req.copy()
            got = guided(req, self.filter)
            self.assertEqual(before, req)
            self.assertIn("scaled_operator", got["guidance"])
            self.assertIn("(realFixedSpace R) x", got["prompt"])
            self.assertIn("c • (L w)", got["prompt"])
            for patch in (dict(role="statement"), dict(module="CombUnipotent.Unitary.Other"),
                          dict(prompt="c • w")):
                self.assertNotIn("scaled_operator", guided(dict(req, **patch), self.filter)["guidance"])

    def test_group_algebra_basis_order(self):
        req = request(module="CombUnipotent.JInduction.JActionBasis",
                      prompt="MonoidAlgebra.basis")
        got = guided(req, self.filter)
        self.assertIn("algebra_basis", got["guidance"])
        self.assertIn("MonoidAlgebra.basis G ℂ", got["prompt"])
        for patch in (dict(role="statement"), dict(module="CombUnipotent.JInductionX"),
                      dict(prompt="Module.Basis")):
            self.assertNotIn("algebra_basis", guided(dict(req, **patch), self.filter)["guidance"])

    def test_gram_composition_varies_both_factors(self):
        req = request(module="CombUnipotent.LeviExtension.InducedPlaneProjectField",
                      prompt="ContinuousAt Inv.inv ((D g)ᴴ * D g)")
        before = req.copy()
        got = guided(req, self.filter)
        self.assertEqual(before, req)
        self.assertIn("gram_composition", got["guidance"])
        self.assertIn("comp_of_eq hg rfl", got["prompt"])
        for patch in (dict(role="statement"), dict(module="CombUnipotent.Other"),
                      dict(prompt="ContinuousAt f x"), dict(prompt="Aᴴ * A")):
            self.assertNotIn("gram_composition", guided(dict(req, **patch), self.filter)["guidance"])

    def test_submodule_supremum_has_an_explicit_family(self):
        req = request(module="CombUnipotent.JInduction.Span", prompt="Submodule.iSup_induction")
        before = req.copy()
        got = guided(req, self.filter)
        self.assertEqual(before, req)
        self.assertIn("submodule_supremum", got["guidance"])
        self.assertIn("motive :=", got["prompt"])
        self.assertIn("iSup_le", got["prompt"])
        for patch in (dict(role="statement"), dict(module="CombUnipotent.Other"),
                      dict(prompt="Submodule.span_induction")):
            self.assertNotIn("submodule_supremum", guided(dict(req, **patch), self.filter)["guidance"])

    def test_cancel_after_reducing_pair_projections(self):
        text = "∃! p : A × A, p.1 = y ∧ p.2 = x - y"
        req = request(module="CombUnipotent.JInduction.Quotient", prompt=text)
        before = req.copy()
        got = guided(req, self.filter)
        self.assertEqual(before, req)
        self.assertIn("pair_projections", got["guidance"])
        self.assertIn("sub_add_cancel", got["prompt"])
        for patch in (dict(role="statement"), dict(module="CombUnipotent.Other"),
                      dict(prompt=text.replace(" - ", " + ")), dict(prompt="∃! x, f x = y - x")):
            self.assertNotIn("pair_projections", guided(dict(req, **patch), self.filter)["guidance"])

    def test_measurable_composition_uses_the_given_spaces(self):
        for prompt in ("MeasurePreserving f μ μ", "IsOpen.measure_pos"):
            req = request(module="CombUnipotent.LeviExtension.InducedRadical", prompt=prompt)
            before = req.copy()
            got = guided(req, self.filter)
            self.assertEqual(req, before)
            self.assertIn("measure_composition", got["guidance"])
            self.assertIn("h.measurable.comp hc.measurable", got["prompt"])
            for patch in (dict(role="statement"), dict(prompt="Continuous f"),
                          dict(module="CombUnipotent.Other")):
                other = guided(dict(req, **patch), self.filter)
                self.assertNotIn("measure_composition", other["guidance"])

    def test_matrix_evaluation_keeps_outer_isometry(self):
        for prompt in ("Matrix.one_apply", "mixColumns", "columnEvaluate"):
            req = request(module="CombUnipotent.Unitary.UFIsomEval", prompt=prompt)
            before = req.copy()
            got = guided(req, self.filter)
            self.assertEqual(req, before)
            self.assertIn("matrix_evaluation", got["guidance"])
            self.assertIn("Finset.sum_eq_single", got["prompt"])
            self.assertIn("congrArg", got["prompt"])
            for patch in (dict(role="statement"), dict(prompt="matrixLift"),
                          dict(module="CombUnipotent.Other")):
                other = guided(dict(req, **patch), self.filter)
                self.assertNotIn("matrix_evaluation", other["guidance"])

    def test_monoid_induction_motive_is_scoped_to_group_algebra_proofs(self):
        req = request(module="CombUnipotent.JInduction.JRowRange",
                      prompt="Type mismatch at MonoidAlgebra.induction_on a")
        before = dict(req)
        got = guided(req, self.filter)
        self.assertEqual(req, before)
        self.assertIn("monoid_motive", got["guidance"])
        self.assertIn("(motive := fun t : MonoidAlgebra", got["prompt"])
        self.assertIn("Leave the motive free for this tactic", got["prompt"])
        self.assertIn("directly with refine", got["prompt"])
        for field in ("goal", "previous_attempt", "kimi_attempt", "module", "role"):
            self.assertEqual(req[field], got[field])
        for extra in (dict(role="statement"), dict(prompt="induction a"),
                      dict(module="CombUnipotent.JInductionX")):
            other = guided(dict(req, **extra), self.filter)
            self.assertNotIn("monoid_motive", other["guidance"])

    def test_ambiguous_group_inverse_and_product_reindexing(self):
        for module, text, key, hint in (
            ("Unitary.UFHSLeft", "open Matrix\\nUse mul_inv_rev on g * h.",
             "group_inverse", "_root_.mul_inv_rev"),
            ("JInduction.JAssembleReindex", "Use Fintype.sum_prod_type to reindex.",
             "product_sum", "e.sum_comp w"),
        ):
            req = request(module="CombUnipotent." + module, prompt=text)
            got = guided(req, self.filter)
            self.assertIn(key, got["guidance"])
            self.assertIn(hint, got["prompt"])
            self.assertEqual(got["goal"], req["goal"])
            for extra in (dict(role="statement"), dict(prompt="map_mul"),
                          dict(module="CombUnipotent.Other")):
                self.assertNotIn(key, guided(dict(req, **extra), self.filter)["guidance"])

    def test_pullback_guidance_is_limited_to_affected_proofs(self):
        for text in ("(S.comp φ).IntertwiningMap A", "(S.comp φ).dual"):
            req = request(module="CombUnipotent.JInduction.JTensor", prompt=text)
            got = guided(req, self.filter)
            self.assertIn("pullback", got["guidance"])
            self.assertIn("Representation.IntertwiningMap (S.comp φ) A", got["prompt"])
            self.assertIn("Representation.dual (S.comp φ)", got["prompt"])
            self.assertTrue(got["prompt"].endswith(text))
            for other in (dict(req, role="statement"), dict(req, prompt="S.dual"),
                          dict(req, module="CombUnipotent.JInductionX")):
                self.assertNotIn("pullback", guided(other, self.filter)["guidance"])

    def test_simple_module_nontrivial_is_an_explicit_theorem(self):
        req = request(module="CombUnipotent.JInduction.JProject",
                      prompt="S.IsIrreducible and Nontrivial S.asModule")
        for original in (req, dict(req, kimi_attempt=1, previous_attempt=None)):
            got = guided(original, self.filter)
            self.assertIn("simple_module", got["guidance"])
            self.assertIn("IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) S.asModule", got["prompt"])
            for name in ("goal", "role", "kimi_attempt", "previous_attempt"):
                self.assertEqual(original[name], got[name])
        for other in (dict(req, role="statement"), dict(req, prompt="S.asModule"),
                      dict(req, module="CombUnipotent.Unitary.UF")):
            self.assertNotIn("simple_module", guided(other, self.filter)["guidance"])

    def test_continuity_of_finite_sums(self):
        for role_number in (1, 3):
            req = request(module="CombUnipotent.Unitary.UFExample",
                          prompt="Continuous (fun t => ∑ i ∈ s, g i t)",
                          kimi_attempt=role_number, previous_attempt=None if role_number == 1 else "old")
            got = guided(req, self.filter)
            self.assertIn("finite_continuity", got["guidance"])
            self.assertIn("continuous_finsetSum s", got["prompt"])
            self.assertTrue(got["prompt"].endswith(req["prompt"]))
            for key in ("goal", "kimi_attempt", "previous_attempt"):
                self.assertEqual(got[key], req[key])
            for patch in (dict(role="statement"), dict(module="CombUnipotent.Other"),
                          dict(prompt="Continuous f"), dict(prompt="∑ i, a i")):
                self.assertNotIn("finite_continuity", guided(dict(req, **patch), self.filter)["guidance"])

    def test_complex_embedding_in_conjugate_sum(self):
        for text in ("Complex.add_conj z", "z + conj z = ↑(2 * z.re)"):
            req = request(module="CombUnipotent.Unitary.UFExample", prompt=text)
            for attempt in (req, dict(req, kimi_attempt=1, previous_attempt=None)):
                got = guided(attempt, self.filter)
                self.assertIn("conjugate_cast", got["guidance"])
                self.assertIn("↑(2 * z.re)", got["prompt"])
                self.assertIn("Complex.ofReal_mul", got["prompt"])
                self.assertEqual(attempt["goal"], got["goal"])
            for patch in (dict(role="statement"), dict(module="CombUnipotent.Other"),
                          dict(prompt="conj z"), dict(prompt="Complex.re z")):
                self.assertNotIn("conjugate_cast", guided(dict(req, **patch), self.filter)["guidance"])

    def test_applied_lambda_in_a_matrix_action(self):
        req = request(module="CombUnipotent.Unitary.UFAction",
                      prompt="unitaryMatrixAction (fun k => T k)")
        got = guided(req, self.filter)
        self.assertIn("applied_function", got["guidance"])
        self.assertIn("dsimp only", got["prompt"])
        for patch in (dict(prompt="matrixTest"), dict(prompt="fun x => x"),
                      dict(role="statement"), dict(module="CombUnipotent.Other")):
            self.assertNotIn("applied_function", guided(dict(req, **patch), self.filter)["guidance"])

    def test_nested_submodules_and_bound_variables(self):
        for module, role, prompt, hint, text in (
                ("JInduction.JRightFirstAmbient", "proof", "V.toSubmodule", "ambient_action", "M.comp"),
                ("JInduction.JRightFirstSummand", "proof", "cellRightSpan", "ambient_action", "Coh"),
                ("JInduction.JRightFirstOnto", "proof", "IntertwiningMap q ≠ 0", "intertwiner_zero", "exfalso"),
                ("LeviExtension.InducedForwardCompact", "proof", "Matrix κ κ ℂ congr_of_eventuallyEq",
                 "matrix_entries", "congrArg"),
                ("Unitary.UFAverageBound", "proof", "HasDerivAt frequency_path_bound",
                 "path_binders", "expected type")):
            req = request(module="CombUnipotent." + module, role=role, prompt=prompt)
            got = guided(req, self.filter)
            self.assertIn(hint, got["guidance"])
            self.assertIn(text, got["prompt"])
            for key in ("goal", "previous_attempt", "kimi_attempt", "role"):
                self.assertEqual(got[key], req[key])
            other = "statement" if role == "proof" else "proof"
            for patch in (dict(module="CombUnipotent.Other"), dict(role=other),
                          dict(prompt="Tendsto atTop cellRightQuotient")):
                self.assertNotIn(hint, guided(dict(req, **patch), self.filter)["guidance"])

    def test_subgroup_and_joint_evaluation_hints(self):
        for module, role, prompt, hint, text in (
                ("JInduction.JRangeFinite", "proof", "∑ x, MonoidAlgebra.single x 1",
                 "algebra_sums", "∑ x ∈ s"),
                ("JInduction.JIntegralGenerated", "proof", "generated φ S P i",
                 "column_stability", "apply_mem_toSubmodule"),
                ("LeviExtension.InducedVelocityJoint", "proof", "Tendsto p",
                 "filter_composites", "Function.comp_def")):
            req = request(module="CombUnipotent." + module, role=role, prompt=prompt)
            got = guided(req, self.filter)
            self.assertIn(hint, got["guidance"])
            self.assertIn(text, got["prompt"])
            for key in ("goal", "previous_attempt", "kimi_attempt", "role"):
                self.assertEqual(got[key], req[key])
            other = "statement" if role == "proof" else "proof"
            for patch in (dict(module="CombUnipotent.Other"), dict(role=other),
                          dict(prompt="Tendsto atTop cellRightQuotient")):
                self.assertNotIn(hint, guided(dict(req, **patch), self.filter)["guidance"])

    def test_velocity_and_column_inference(self):
        for module, role, prompt, hint, text in (
                ("JInduction.JColumnSupport", "proof", "rankColumn P v).toRepresentation",
                 "submodule_action", "Submodule.addCommGroup"),
                ("LeviExtension.InducedEvalPath", "proof", "ContinuousAt p 0",
                 "continuity_base", "comp_of_eq"),
                ("LeviExtension.InducedVelocityJoint", "proof", "ContinuousAt.comp",
                 "continuity_base", "Prod.fst")):
            req = request(module="CombUnipotent." + module, role=role, prompt=prompt)
            got = guided(req, self.filter)
            self.assertIn(hint, got["guidance"])
            self.assertIn(text, got["prompt"])
            for key in ("goal", "previous_attempt", "kimi_attempt", "role"):
                self.assertEqual(got[key], req[key])
            other = "statement" if role == "proof" else "proof"
            for patch in (dict(module="CombUnipotent.Other"), dict(role=other),
                          dict(prompt="Tendsto atTop cellRightQuotient")):
                self.assertNotIn(hint, guided(dict(req, **patch), self.filter)["guidance"])

    def test_carrier_restriction_and_dyadic_hints(self):
        for module, role, prompt, hint, text in (
                ("JInduction.JColumnVerma", "proof", "Z.irreducible Z.basis",
                 "coherent_bases", "Coh (P.system"),
                ("JInduction.JRightFirstEmbed", "proof", "U.comp H.subtype",
                 "restricted_type", "Representation.IntertwiningMap"),
                ("JInduction.JRightFirstOriginal", "proof", "U.dual.comp",
                 "restricted_type", "inverse action"),
                ("Unitary.UFPolynomialExclude", "proof", "Complex.I • dyadic_mesh",
                 "dyadic_scalar", "norm_cast"),
                ("Unitary.UFPolynomialControl", "statement", "N ≤ i → ∀ y, A (n i)",
                 "indexed_tail", "vector binder")):
            req = request(module="CombUnipotent." + module, role=role, prompt=prompt)
            got = guided(req, self.filter)
            self.assertIn(hint, got["guidance"])
            self.assertIn(text, got["prompt"])
            for key in ("goal", "previous_attempt", "kimi_attempt", "role"):
                self.assertEqual(got[key], req[key])
            other = "statement" if role == "proof" else "proof"
            for patch in (dict(module="CombUnipotent.Other"), dict(role=other),
                          dict(prompt="Tendsto atTop cellRightQuotient")):
                self.assertNotIn(hint, guided(dict(req, **patch), self.filter)["guidance"])

    def test_two_basis_images_and_dual_maps_are_role_specific(self):
        for module, role, prompt, hint, text in (
                ("LeviExtension.InducedBasisPull", "proof", "OrthonormalBasis",
                 "basis_pair", "Module.Basis.map_apply"),
                ("LeviExtension.InducedBasisChoose", "proof", "levi_basis_pull",
                 "basis_pair", "hF.comp hL"),
                ("LeviExtension.InducedBasisEntries", "statement", "(κ : Type)",
                 "basis_index", "explicit (κ : Type)"),
                ("JInduction.JPowerDualPoint", "proof", "symmetricCovector",
                 "cartan_evaluation", "K.form"),
                ("JInduction.JPowerDualTranspose", "proof", "R.dualElement",
                 "cartan_evaluation", "on weights"),
                ("JInduction.JPowerDualUpgrade", "proof", "Representation.Equiv.mk",
                 "dual_map", "LinearMap.ext"),
                ("JInduction.JColumnBidual", "proof", "Representation.Equiv.mk",
                 "dual_map", "LinearMap.ext")):
            req = request(module="CombUnipotent." + module, role=role, prompt=prompt)
            got = guided(req, self.filter)
            self.assertIn(hint, got["guidance"])
            self.assertIn(text, got["prompt"])
            for key in ("goal", "previous_attempt", "kimi_attempt", "role"):
                self.assertEqual(got[key], req[key])
            other = "statement" if role == "proof" else "proof"
            for patch in (dict(module="CombUnipotent.Other"), dict(role=other),
                          dict(prompt="Tendsto atTop cellRightQuotient")):
                self.assertNotIn(hint, guided(dict(req, **patch), self.filter)["guidance"])

    def test_quotient_and_domain_review_is_scoped_to_the_role(self):
        for module, role, prompt, hint, text in (
                ("JInduction.JRightQuotLiftRight", "proof",
                 "cell_quotient_ambient cellRightQuotient",
                 "quotient_parameters", "source carrier Z"),
                ("JInduction.JRightQuotProjection", "proof", "mkQ",
                 "quotient_map", "toLinearMap"),
                ("JInduction.JRightQuotLift", "proof", "Nat.card G",
                 "quotient_map", "Nat.cast_ne_zero.mpr"),
                ("Unitary.UFOutputFamily", "proof", "Tendsto Complex.I • x",
                 "domain_limit", "simp only"),
                ("Unitary.UFOutputImaginary", "statement",
                 "(W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W]",
                 "domain_binders", "Repeat each binder")):
            req = request(module="CombUnipotent." + module, role=role, prompt=prompt)
            got = guided(req, self.filter)
            self.assertIn(hint, got["guidance"])
            self.assertIn(text, got["prompt"])
            for key in ("goal", "previous_attempt", "kimi_attempt", "role"):
                self.assertEqual(got[key], req[key])
            other = "statement" if role == "proof" else "proof"
            for patch in (dict(module="CombUnipotent.Other"), dict(role=other),
                          dict(prompt="Tendsto atTop cellRightQuotient")):
                self.assertNotIn(hint, guided(dict(req, **patch), self.filter)["guidance"])

    def test_coordinates_carriers_and_translates(self):
        for module, prompt, hint, text in (
                ("LeviExtension.InducedShearAbsolute",
                 "realFrameEntry levi_frame_coordinate",
                 "frame_coordinate", "Module.Basis.coord_apply"),
                ("JInduction.JDualExclude", "rightAction right_dual_split",
                 "coherent_carrier", "Coh (P.system c.χ lam)"),
                ("Unitary.UFDomainTranslate", "smul_sum",
                 "unitary_translate", "Finset.smul_sum")):
            req = request(module="CombUnipotent." + module, prompt=prompt)
            got = guided(req, self.filter)
            self.assertIn(hint, got["guidance"])
            self.assertIn(text, got["prompt"])
            self.assertEqual(got["goal"], req["goal"])
            for patch in (dict(module="CombUnipotent.Other"), dict(role="statement"),
                          dict(prompt="radicalCoordinate rightAction smul_comm")):
                self.assertNotIn(hint, guided(dict(req, **patch), self.filter)["guidance"])

    def test_right_action_and_dual_prompts(self):
        for prompt, hint, text in (
                ("Subgroup.mem_top", "subgroup_element", "Subgroup.mem_top (g⁻¹)"),
                ("hG : R.integralGroup lam = ⊤, g⁻¹", "subgroup_element", "takes the element"),
                ("MonoidAlgebra.induction_on U.dual.asAlgebraHom",
                 "dual_evaluation", "Representation.asAlgebraHom_of")):
            req = request(module="CombUnipotent.JInduction.JDualSingleton", prompt=prompt)
            got = guided(req, self.filter)
            self.assertIn(hint, got["guidance"])
            self.assertIn(text, got["prompt"])
            self.assertEqual(got["goal"], req["goal"])
            for patch in (dict(module="CombUnipotent.Other"), dict(role="statement"),
                          dict(prompt="MonoidAlgebra.induction_on, integralGroup")):
                self.assertNotIn(hint, guided(dict(req, **patch), self.filter)["guidance"])

    def test_trace_of_a_matrix_power(self):
        for text in ("LinearMap.toMatrix_pow", "Matrix.trace (LinearMap.toMatrix e e f ^ r)"):
            req = request(module="CombUnipotent.Unitary.UFContractTrace", prompt=text)
            got = guided(req, self.filter)
            self.assertIn("matrix_power", got["guidance"])
            self.assertIn("rw [LinearMap.toMatrix_pow]", got["prompt"])
            self.assertEqual(got["goal"], req["goal"])
            for patch in (dict(module="CombUnipotent.Other"), dict(role="statement"),
                          dict(prompt="LinearMap.toMatrix e e f")):
                self.assertNotIn("matrix_power", guided(dict(req, **patch), self.filter)["guidance"])

    def test_pointwise_modulus_rewrite_reduces_the_integrands(self):
        for head in ("D.jac", "levi_normalized_det"):
            req = request(module="CombUnipotent.LeviExtension.InducedNormalizeHaar",
                          prompt="∫ t, D.δ (D.q t) using " + head)
            got = guided(req, self.filter)
            self.assertIn("integral_substitution", got["guidance"])
            self.assertIn("dsimp only", got["prompt"])
            self.assertEqual(got["goal"], req["goal"])
            for patch in (dict(role="statement"), dict(module="CombUnipotent.Other"),
                          dict(prompt="D.δ and D.jac"), dict(prompt="∫ t, D.δ t"),
                          dict(prompt="∫ t, f t by D.jac")):
                current = guided(dict(req, **patch), self.filter)
                self.assertNotIn("integral_substitution", current["guidance"])

    def test_explicit_column_carrier_at_support_other(self):
        req = request(module="CombUnipotent.JInduction.JSepBound",
                      prompt="support_other on (rankColumn P v).toRepresentation")
        got = guided(req, self.filter)
        self.assertIn("column_type", got["guidance"])
        self.assertIn("submodule as the explicit type", got["prompt"])
        for patch in (dict(role="statement"), dict(module="CombUnipotent.Other"),
                      dict(prompt="rankColumn P v"), dict(prompt="support_other")):
            self.assertNotIn("column_type", guided(dict(req, **patch), self.filter)["guidance"])

    def test_zero_multiplicity_in_a_general_target(self):
        for lemma in ("Module.finrank_pos_iff", "Module.finrank_eq_zero_of_subsingleton"):
            req = request(module="CombUnipotent.JInduction.JSepOther",
                          prompt="Use " + lemma + " on U.IntertwiningMap P")
            got = guided(req, self.filter)
            self.assertIn("zero_finrank", got["guidance"])
            self.assertIn("Module.finrank_eq_zero_of_subsingleton ℂ _", got["prompt"])
            for patch in (dict(role="statement"), dict(module="CombUnipotent.Other"),
                          dict(prompt=lemma), dict(prompt="IntertwiningMap")):
                self.assertNotIn("zero_finrank", guided(dict(req, **patch), self.filter)["guidance"])

    def test_product_topology_hint_requires_both_skew_factors(self):
        req = request(module="CombUnipotent.LeviExtension.InducedModulusPoint",
                      prompt="Matrix κ κ ℂ, BorelSpace (X × Z)")
        got = guided(req, self.filter)
        self.assertIn("product_borel", got["guidance"])
        self.assertIn("radical_subspace_second_countable", got["prompt"])
        for patch in (dict(role="statement"), dict(module="CombUnipotent.Other"),
                      dict(prompt="Matrix κ κ ℂ and BorelSpace L"),
                      dict(prompt="BorelSpace (X × Z)"), dict(prompt="Matrix with X × Z")):
            self.assertNotIn("product_borel", guided(dict(req, **patch), self.filter)["guidance"])

    def test_joint_measurability_on_induction_subgroups(self):
        for text in ("MeasurableMul₂ K", "OrbitModel Q", "orbit_slice_decomposition R"):
            req = request(module="CombUnipotent.LeviExtension.InducedExample", prompt=text)
            got = guided(req, self.filter)
            self.assertIn("subgroup_measure", got["guidance"])
            self.assertIn("SecondCountableTopology", got["prompt"])
            self.assertIn("MeasurableMul₂ K", got["prompt"])
            self.assertIn("inferInstanceAs (SecondCountableTopology ↥(K : Set G))", got["prompt"])
            for patch in (dict(role="statement"), dict(module="CombUnipotent.Other"),
                          dict(prompt="Measurable f")):
                self.assertNotIn("subgroup_measure", guided(dict(req, **patch), self.filter)["guidance"])

    def test_real_cross_term_position_in_complex_norm_expansion(self):
        req = request(module="CombUnipotent.Unitary.UFExample", prompt="norm_add_sq (𝕜 := ℂ)")
        got = guided(req, self.filter)
        self.assertIn("norm_expansion", got["guidance"])
        self.assertIn("‖x‖ ^ 2 + 2 * RCLike.re (inner ℂ x y) + ‖y‖ ^ 2", got["prompt"])
        self.assertIn("ring or linarith", got["prompt"])
        for patch in (dict(role="statement"), dict(module="CombUnipotent.Other"),
                      dict(prompt="norm_add_sq (𝕜 := ℝ)"), dict(prompt="Complex.re z")):
            self.assertNotIn("norm_expansion", guided(dict(req, **patch), self.filter)["guidance"])

    def test_real_division_on_initial_proofs_and_retries(self):
        for mod in ("CombUnipotent.Unitary.UFTestHeight",
                    "CombUnipotent.LeviExtension.InducedModHalf"):
            for n in (1, 3):
                req = request(module=mod, prompt="For real x, show x / b ≤ y / d.",
                              kimi_attempt=n, previous_attempt=None if n == 1 else "prior")
                got = guided(req, self.filter)
                self.assertIn("positive_division", got["guidance"])
                self.assertIn("div_le_div_iff₀ hb hd", got["prompt"])
                self.assertIn("a * d ≤ c * b", got["prompt"])
                self.assertTrue(got["prompt"].endswith(req["prompt"]))
                for field in ("goal", "role", "kimi_attempt", "previous_attempt"):
                    self.assertEqual(req[field], got[field])

    def test_real_division_scope(self):
        req = request(module="CombUnipotent.Unitary.UFTestHeight",
                      prompt="Use the real lemma div_le_div_iff with positive denominators.")
        self.assertIn("positive_division", guided(req, self.filter)["guidance"])
        for other in (dict(req, role="statement"), dict(req, prompt="Use orthogonality."),
                      dict(req, module="CombUnipotent.CountingProof.HOneRow")):
            self.assertNotIn("positive_division", guided(other, self.filter)["guidance"])

    def test_intertwining_arguments_on_induction_proofs(self):
        req = request(module="CombUnipotent.JInduction.JGenerateImage",
                      prompt="Use f : A.IntertwiningMap (P.comp φ).")
        got = guided(req, self.filter)
        self.assertIn("intertwiners", got["guidance"])
        self.assertIn("IntertwiningMap.isIntertwining X Y F g v", got["prompt"])
        self.assertIn("IntertwiningMap.mem_ker X Y F v", got["prompt"])
        self.assertIn("Representation.IntertwiningMap.ext leaves equality", got["prompt"])
        self.assertIn("Apply LinearMap.ext before introducing the vector", got["prompt"])
        self.assertNotIn("multiplicities", got["guidance"])
        self.assertIn("intertwiners", guided(dict(req, prompt="S : Subrepresentation P"),
                                             self.filter)["guidance"])
        for other in (dict(req, role="statement"), dict(req, prompt="Unrelated."),
                      dict(req, module="CombUnipotent.AC.SeedMatch")):
            self.assertNotIn("intertwiners", guided(other, self.filter)["guidance"])

    def test_induction_multiplicity_hints_preserve_attempts(self):
        req = request(module="CombUnipotent.JInduction.JGenerateSource",
                      prompt="finrank ℂ (A.IntertwiningMap B) = 1")
        got = guided(req, self.filter)
        self.assertIn("multiplicities", got["guidance"])
        self.assertIn("intertwiners", got["guidance"])
        self.assertIn("finrank_eq_one_iff_of_ne_zero' v hv", got["prompt"])
        self.assertNotIn("Module.finrank_eq_one", got["prompt"])
        self.assertNotIn("multiplicities", guided(dict(req, role="statement"),
                                                self.filter)["guidance"])
        self.assertNotIn("multiplicities", guided(dict(req, module="CombUnipotent.JInductionX"),
                                                self.filter)["guidance"])
        for field in ("goal", "role", "kimi_attempt", "previous_attempt"):
            self.assertEqual(req[field], got[field])
        self.assertTrue(got["prompt"].endswith(req["prompt"]))

    def test_pinned_coordinate_api_is_scoped(self):
        req = request(module="CombUnipotent.CountingProof.HOneQSum",
                      prompt="Use Finsupp.finset_sum_apply.")
        got = guided(req, self.filter)
        self.assertIn("coordinates", got["guidance"])
        self.assertIn("Finsupp.finsetSum_apply", got["prompt"])
        self.assertNotIn("coordinates", guided(dict(req, role="statement"), self.filter)["guidance"])
        self.assertNotIn("coordinates", guided(dict(req, prompt="A root."), self.filter)["guidance"])

    def test_right_type_projection_hint(self):
        req = request(role="statement", module="CombUnipotent.CountingProof.HOneFIndex",
                      prompt="For (S : Resolution W L) show the formula using S.action l.")
        got = guided(req, self.filter)
        self.assertIn("right-types", got["guidance"])
        self.assertEqual(got["goal"], req["goal"])
        self.assertNotIn("right-types", guided(dict(req, prompt="Unrelated."), self.filter)["guidance"])

    def test_same_goal_and_budgets_new_prompt(self):
        req = request()
        got = guided(req, self.filter)
        self.assertEqual(req, request())
        for key in ("module", "goal", "kimi_attempt", "previous_attempt", "role"):
            self.assertEqual(got[key], req[key])
        self.assertTrue(got["prompt"].endswith(req["prompt"]))
        self.assertEqual(got["prompt_sha"], hashlib.sha256(got["prompt"].encode()).hexdigest())
        self.assertEqual(got, guided(req, self.filter))
        self.assertIn("carrier", got["guidance"])
        self.assertNotIn("operators", got["guidance"])
        with self.assertRaises(ValueError):
            guided(got, self.filter)

    def test_matrix_carrier_hint_follows_the_augmentation_proof(self):
        req = request(module="CombUnipotent.AC.AugmentFactor",
                      prompt="Inputs in matrixLie Q, equality on M.action.fibre.d.")
        got = guided(req, self.filter)
        self.assertIn("matrix-carrier", got["guidance"])
        self.assertIn("Q.g", got["prompt"])
        self.assertEqual(got["goal"], req["goal"])
        self.assertEqual(got["kimi_attempt"], req["kimi_attempt"])
        for other in (dict(req, role="statement"), dict(req, module="CombUnipotent.AC.SeedMap"),
                      dict(req, prompt="A character."), dict(req, prompt="matrixLie Q")):
            self.assertNotIn("matrix-carrier", guided(other, self.filter)["guidance"])

    def test_operator_scope_and_statement_separation(self):
        got = guided(request(module="CombUnipotent.CountingProof.HOneRLeft"), self.filter)
        self.assertIn("operators", got["guidance"])
        self.assertNotIn("carrier", got["guidance"])
        stmt = guided(request(role="statement"), self.filter)
        self.assertEqual(stmt["guidance"], ["binders", "scope"])
        self.assertNotIn("carrier", guided(request(module="CombUnipotent.Other"),
                                            self.filter)["guidance"])

    def test_unrelated_requests_are_untouched(self):
        for req in (request(provider="codex"), request(library_fragment=False),
                    request(design=True), request(role="definition")):
            self.assertIs(guided(req, self.filter), req)

    def test_receipt_hint_follows_the_statement_checklist(self):
        stmt = request(role="statement", checklist="spec")
        got = guided(stmt, self.filter)
        self.assertEqual(got["guidance"], ["receipt", "binders", "scope"])
        self.assertIn("KIMI-CHECK name | symbol", got["prompt"])
        self.assertEqual(got["checklist"], stmt["checklist"])
        self.assertNotIn("receipt", guided(request(checklist="spec"), self.filter)["guidance"])

    def test_witness_and_namespace_hints_follow_proof_scope(self):
        line = guided(request(), self.filter)
        self.assertIn("witness", line["guidance"])
        self.assertIn("refine ⟨a, ?_⟩", line["prompt"])
        self.assertNotIn("rightWord", line["prompt"])
        op = guided(request(module="CombUnipotent.CountingProof.HOnePStar"), self.filter)
        self.assertIn("OAI.KLInvariance.Hecke", op["prompt"])
        self.assertNotIn("witness", op["guidance"])

    def test_laurent_coefficients_only_on_column_proofs(self):
        module = "CombUnipotent.CountingProof.HOneVConst"
        col = guided(request(module=module), self.filter)
        self.assertEqual(col["guidance"][:2], ["coefficients", "operators"])
        self.assertIn("map_zsmul h n f", col["prompt"])
        for req in (request(module=module, role="statement"),
                    request(module="CombUnipotent.CountingProof.HOnePStar"),
                    request(module="CombUnipotent.AC.SeedTotalSurj")):
            self.assertNotIn("coefficients", guided(req, self.filter)["guidance"])

    def test_coxeter_cancellation_has_an_implicit_group_element(self):
        module = "CombUnipotent.CountingProof.HOneVDescent"
        hint = "cs.simple_mul_simple_cancel_left i x"
        req = request(module=module, prompt=hint)
        got = guided(req, self.filter)
        self.assertEqual(got["guidance"][0], "cancellation")
        self.assertIn("(w := x) i", got["prompt"])
        self.assertTrue(got["prompt"].endswith(hint))
        self.assertEqual(got["goal"], req["goal"])
        for other in (request(module=module), request(prompt=hint),
                      request(module=module, role="statement", prompt=hint)):
            self.assertNotIn("cancellation", guided(other, self.filter)["guidance"])
        dual = guided(request(module="CombUnipotent.CountingProof.HOneDSign"), self.filter)
        self.assertIn("coefficients", dual["guidance"])

    def test_use_project_lemmas_with_explicit_coxeter_argument(self):
        module = "CombUnipotent.CountingProof.HOneDOff"
        req = request(module=module, prompt="cs.simple_mul_simple_cancel_left (w := x) i")
        got = guided(req, self.filter)
        self.assertEqual(got["guidance"][0], "project-lemmas")
        self.assertIn("simple_sum cs i F", got["prompt"])
        self.assertIn("Equiv.sum_comp e F", got["prompt"])
        self.assertIn("Equiv.Perm.sum_comp", got["prompt"])
        self.assertNotIn("cancellation", got["guidance"])
        self.assertEqual(got["goal"], req["goal"])
        for other in (request(module=module, role="statement"), request(),
                      request(module="CombUnipotent.CountingProof.HOneVInvEntry")):
            self.assertNotIn("project-lemmas", guided(other, self.filter)["guidance"])

    def test_finite_prefix_hint_is_limited_to_statement_scope(self):
        stmt = request(role="statement", module="CombUnipotent.CountingProof.HOneQApply",
                       prompt="For [Fintype I] prove the formula.", checklist="spec")
        got = guided(stmt, self.filter)
        self.assertEqual(got["guidance"][:2], ["finite-binder", "receipt"])
        self.assertIn("exact Lean prefix", got["prompt"])
        for patch in (dict(role="proof"), dict(module="CombUnipotent.AC.SeedMatch"),
                      dict(prompt="Use the basis lemma.")):
            self.assertNotIn("finite-binder", guided(dict(stmt, **patch), self.filter)["guidance"])

    def test_finite_import_does_not_restrict_a_general_statement(self):
        args = dict(role="statement", module="CombUnipotent.CountingProof.HOneQSignOne")
        stmt = '"statement": "With no extra binders, show the identity."'
        prompt = 'Preamble\n{' + stmt + ', "context": "variable [Fintype W]"}'
        got = guided(request(**args, prompt=prompt), self.filter)
        self.assertIn("general-binder", got["guidance"])
        self.assertNotIn("finite-binder", got["guidance"])
        for field in ('"statement": "For (x : W), show the identity."',
                      '"statement": null', '"statement": invalid'):
            other = guided(request(**args, prompt=prompt.replace(stmt, field)), self.filter)
            self.assertNotIn("general-binder", other["guidance"])
            self.assertNotIn("finite-binder", other["guidance"])
        field = '"statement": "For [Fintype W] (x : W), show the identity."'
        finite = guided(request(**args, prompt=prompt.replace(stmt, field)), self.filter)
        self.assertIn("finite-binder", finite["guidance"])

    def test_image_involution_hint_tracks_the_rewriting_problem(self):
        req = request(module="CombUnipotent.CountingProof.HOneWTwice",
                      prompt="Use Set.image_image to prove Function.Involutive.")
        got = guided(req, self.filter)
        self.assertEqual(got["guidance"][0], "involution")
        self.assertIn("nested image", got["prompt"])
        for patch in (dict(role="statement"), dict(prompt="Use Set.image_image.")):
            self.assertNotIn("involution", guided(dict(req, **patch), self.filter)["guidance"])

    def test_bytes_and_room_for_retry(self):
        for size in (200, 4800, 6319, 6550, 7100, 7999, 8192):
            req = request(prompt="ℂ" * size)
            got = guided(req, self.filter)
            self.assertTrue(got["prompt"].endswith(req["prompt"]))
            self.assertLessEqual(len(got["prompt"].encode()), LIMIT)
            if got is not req:
                self.assertLessEqual(len(got["prompt"].encode()), LIMIT - 4608)
        self.assertNotIn("guidance", guided(request(prompt="ℂ" * 8192), self.filter))

    def test_reject_oversize_and_unreviewed_text(self):
        for text in ("ℂ" * 8193, "unreviewed"):
            with self.assertRaises(ValueError):
                guided(request(prompt=text), self.filter)
        with self.assertRaises(ValueError):
            guided(request(), re.compile("Lean guidance"))

# Kimi statement self-check

After drafting, reread the proposed signature against the supplied context.
Correct any discrepancy before returning it. Check the following items.

1. Match the requested theorem name, namespace, universes, binder order,
   explicit and implicit arguments, and typeclass instances. Reuse variables
   already in scope. Keep every hypothesis and the exact quantifier range.
   Read the surrounding section variables and check which arguments stay
   explicit. Bind any parameter used only in the proof explicitly. For a
   structure, check every field against the full declaration, including
   the last field. When applying a partially explicit term such as
   `(@f x)`, check whether Lean inserts the next implicit argument
   outside the parentheses. Keep the arguments supplied explicitly
   in the same application of `@f`.
2. Copy Lean identifiers from the supplied declarations with the same case
   and qualification. For the point fibre of an ideal layer, use `Fibre`,
   as in `OrbitRanks.weak`. A field named `fibre` has a different meaning.
   For a submodule `J : Submodule A N`, write the quotient type as
   `N ⧸ J`. The lemmas in `Submodule.Quotient` use this quotient.
   Check the namespace where a symbol was declared. For example, the
   `power` in `OrbitRanks.reads` is `Moment.power`. When a receipt is
   requested, cite an identifier present in both the supplied context
   and the new signature.
3. Check both sides of each equality, the direction of each implication,
   and all source and target modules. Preserve coercions, scalar rings,
   subtypes, index sets, and the location of casts in finite sums.
   In `OrbitRanks.weak`, Lean casts each dimension to an integer before
   summing. Inspect the elaborated types if a cast rewrite fails. A broad
   simplification may reduce the intended equality to `True` on one side.
   In a Laurent module over an annihilator quotient, preserve the supplied
   abbreviation for the coefficient ring. Check paired delimiters around
   nested applications before closing the surrounding binder.
4. Compare the conclusion with the written proof and the intended use.
   Include zero and empty cases unless the source excludes them. Respect
   the requested output format and keep the self-check outside Lean.
5. Check the spelling of identifiers. Lean tokenizes an unescaped λ
   as a binder. Use the quoted identifier `«λ₀»` if the section uses
   that name. A variable introduced as `hchar` avoids the same issue.
6. When SHEAF requests a KIMI-CHECK receipt, verify the literal separator
   ` | ` with one space on each side. For a theorem named `path_graph_map`
   with `power_bound` in its signature the separate line reads
   `KIMI-CHECK path_graph_map | power_bound`. Substitute the actual
   short name and an identifier from its signature.

If required context is missing, return NEEDS_GPT. Never claim that Lean ran.

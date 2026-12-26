# unipotentrepn

## Lean formalization

[Read the tagged blueprint](https://jiajunma.github.io/unipotentrepn/reader.html) ·
[Download the blueprint](docs/blueprint.pdf) ·
[Two-page correction](papers/BMSZ_correction.pdf) ·
[Integral correction](papers/BMSZ_integral_correction.pdf) ·
[Signs and combinatorial corrections](papers/BMSZ_combinatorial_corrections.md) ·
[Proof scope](lean/blueprint/src/chapters/status.tex)

The corrections and the blueprint use the [JAMS edition of Construction
and unitarity](https://doi.org/10.1090/jams/1082) published online
September 21, 2026. Page numbers refer to the PDF starting at page 1.
[Counting and reduction](papers/BMSZ_counting_reduction_v4.pdf) uses v4.

The [Lean entry point](lean/CombUnipotent.lean) imports the classical spaces,
counting and associated-cycle algorithms, [nilpotent orbits](lean/CombUnipotent/Orbit)
and [integral estimates](lean/CombUnipotent/Analysis).
The blueprint follows [orbit induction](https://jiajunma.github.io/unipotentrepn/reader.html#chap:induction)
from the complex collapse to signed cycles, then compares these with
[double lifting](https://jiajunma.github.io/unipotentrepn/reader.html#chap:matching).
The [geometric proof of (9.33)](https://jiajunma.github.io/unipotentrepn/reader.html#chap:complex_induction)
derives the collapse for an arbitrary nilpotent GL block from the
nonempty Zariski open intersection condition. The
[special orthogonal calculation](https://jiajunma.github.io/unipotentrepn/reader.html#thm:levi_geometry)
also distinguishes the very even branches of Counting (2.11).
The [block calculation](https://jiajunma.github.io/unipotentrepn/reader.html#chap:parabolic)
derives the Jordan ranks and real centralizer indices of the representatives
in Appendix A. The [primitive forms](https://jiajunma.github.io/unipotentrepn/reader.html#chap:primitive)
read the signed diagrams from the matrices and give the same signatures
as the standard strings in (9.6).
The [converse construction](https://jiajunma.github.io/unipotentrepn/reader.html#thm:all_representatives)
realizes every signed summand for any fixed complement in (A.7).
The [matrix cycle](https://jiajunma.github.io/unipotentrepn/reader.html#thm:matrix_cycle)
has exactly this support with coefficients given by the actual
centralizer indices. The [open intersection theorem](https://jiajunma.github.io/unipotentrepn/reader.html#thm:open_cycle)
recovers this cycle directly from Definitions A.1 and A.2.
Proposition 9.5 still uses the representation-theoretic wavefront comparison.
For an arbitrary dual orbit, the
[mixed-parity calculation](https://jiajunma.github.io/unipotentrepn/reader.html#chap:levi)
computes both sides of the partition identity in counting (2.11).
For good parity, [Proposition 10.2](https://jiajunma.github.io/unipotentrepn/reader.html#thm:all_pairs)
is proved by signature-preserving bijections for arbitrary primitive
selections. The [count in Section 8.4](https://jiajunma.github.io/unipotentrepn/reader.html#cor:count_main)
gives the combinatorial factor of Theorem 2.27 in all six types.
The comparison with representations uses Corollary 8.7.

### Counting a dual partition

With a single B tag, [the original unweighted count](https://jiajunma.github.io/unipotentrepn/reader.html#thm:standalone_count)
counts paintings for any one primitive selection. The
[comparison of lifting conventions](https://jiajunma.github.io/unipotentrepn/reader.html#thm:standalone_lift)
specifies the change of marks on the full integral cycle.

The [validated count](https://jiajunma.github.io/unipotentrepn/reader.html#thm:validated_count)
accepts decreasing positive rows, the group label and an ordered signature in
complex dimensions. In Counting the orthogonal groups are special orthogonal.
Use `.M` for the metaplectic group. The optional final argument distinguishes the
two nonempty very even orbits of type D* according to (8.4), with default `.I`.

```lean
import CombUnipotent.CountingProof.Count
open BMSZ.Counting

example : count? [3,2,2,1] .D (4,4) = some 4 := by decide +kernel
example : count? [2,2] .Dstar (2,2) .II = some 0 := by decide +kernel
example : count? [3,2,2] .Cstar (3,3) = none := by decide +kernel
```

An invalid partition or signature gives `none`. A valid input with empty
index set gives `some 0`. The proof of `count?_spec` identifies the output
with the size of the index set in Corollary 8.7. The [bad parity bijection](https://jiajunma.github.io/unipotentrepn/reader.html#prop:bad_gl)
uses the common dots of Definition 2.24(1) in Definition 8.5.
The [Weyl and Pieri chapter](https://jiajunma.github.io/unipotentrepn/reader.html#chap:weyl)
derives the same indices from the paths in the branching formulas.
The [Pieri proof](https://jiajunma.github.io/unipotentrepn/reader.html#thm:specht_pieri)
uses [Specht modules adapted from OpenAI](lean/CombUnipotent/Specht/README.md).
It proves both multiplicity rules by commuting strips and uses the
actual Hom dimensions in the [weighted count](https://jiajunma.github.io/unipotentrepn/reader.html#cor:weighted_paths).
The [pairing rules](https://jiajunma.github.io/unipotentrepn/reader.html#thm:matching_rule)
give (7.10) and (7.14) for the signed permutation embedding.
The resulting multiplicities recover the real and quaternionic products
and the [unitary list length at each signature](https://jiajunma.github.io/unipotentrepn/reader.html#thm:matching_unitary).
The [diagonal Weyl calculation](https://jiajunma.github.io/unipotentrepn/reader.html#thm:weyl_diagonal)
and the [oriented Cartan](https://jiajunma.github.io/unipotentrepn/reader.html#thm:cartan_split_label)
identify type I in (8.4) and (8.16) and recover the exceptional count for D*.
The [sign expansion](https://jiajunma.github.io/unipotentrepn/reader.html#thm:signed_symmetric)
proves both symmetric-group induction rules of (8.16) in Hom dimensions,
including the version with an extra direct factor.
The [even subgroup classification](https://jiajunma.github.io/unipotentrepn/reader.html#thm:even_complete)
includes rank zero. The [two paired inductions](https://jiajunma.github.io/unipotentrepn/reader.html#thm:paired_sums)
are checked against every irreducible, with the change of Cartan coordinates explicit.
The [signed Pieri calculation](https://jiajunma.github.io/unipotentrepn/reader.html#thm:signed_count)
derives the six signature counts from the ordered signed Weyl multiplicities,
keeping the parameters of each inducing factor.
The [Cartan sum](https://jiajunma.github.io/unipotentrepn/reader.html#thm:cartan_count)
starts from the corrected finite group inductions in Propositions 8.1 and 8.2.
It proves the reduction at the [joint parity subgroup](https://jiajunma.github.io/unipotentrepn/reader.html#prop:joint_parity)
and derives the very even exception. The coherent continuation formulas
and the identification of the Lusztig cell labels remain inputs.
The [string calculation](https://jiajunma.github.io/unipotentrepn/reader.html#chap:weights)
gives the doubled infinitesimal character, the integral Weyl group,
the two indices in (6.22) and the dominant representatives in Lemma 6.6.
The [type A label](https://jiajunma.github.io/unipotentrepn/reader.html#chap:type_a_cell)
is recovered from the stabilizer by the first occurrence of Specht modules
in homogeneous polynomials. The sum at the end of the chapter uses the
branching terms of Propositions 7.1 through 7.3.

For the groups of the construction paper use
[`BMSZ.Construction.count?`](https://jiajunma.github.io/unipotentrepn/reader.html#cor:full_count).
It includes the determinant coordinate on the residual orthogonal
factor. For example, the count for `[3,2,2,1]` and signature `(4,4)`
is 4 for SO and 8 for O. For the very even `[2,2]` at `(2,2)`
one SO orientation suffices and the O count is 2.

```lean
import CombUnipotent.Construction.Examples
open BMSZ

example : Counting.count? [3,2,2,1] .D (4,4) = some 4 := by decide +kernel
example : Construction.count? [3,2,2,1] .D (4,4) = some 8 := by decide +kernel
example : Construction.count? [2,2] .D (2,2) = some 2 := by decide +kernel
```

The [exhaustion argument](https://jiajunma.github.io/unipotentrepn/reader.html#thm:exhaustion)
derives the full count from the connected one. Its hypotheses specify
the use of Howe correspondence, the associated cycle of the theta lift
and Clifford theory.

The [real Witt index](https://jiajunma.github.io/unipotentrepn/reader.html#thm:real_flags)
determines the allowed dimensions of isotropic flags on an arbitrary
classical space. The [ambient induction theorem](https://jiajunma.github.io/unipotentrepn/reader.html#thm:ambient_induction)
uses the actual real centralizer and the given isotropic subspace
in the original group.

For [Counting (2.11)](https://jiajunma.github.io/unipotentrepn/reader.html#thm:levi_211)
the kernel and image filtrations recover the unique inducing subspace.
Lean computes the Jordan types on this subspace and on its orthogonal
subquotient, including a nonzero nilpotent on the general linear block.
The [dense intersection theorem](https://jiajunma.github.io/unipotentrepn/reader.html#thm:levi_geometry)
proves the geometric orbit identity on the Levi orbit plus the
nilradical and on every translate with both diagonal matrices fixed.

The [classification of real forms](https://jiajunma.github.io/unipotentrepn/reader.html#thm:cartan_classification)
identifies all compatible Cartan operators up to conjugacy. The
[orientation calculation](https://jiajunma.github.io/unipotentrepn/reader.html#prop:top_pairing)
corrects the pairing before Counting (6.4) and determines
[which flag classes have real points](https://jiajunma.github.io/unipotentrepn/reader.html#thm:flag_classes).
Every [admissible signed diagram](https://jiajunma.github.io/unipotentrepn/reader.html#thm:signed_exists)
is realized on the specified real form. The
[complex nilpotent classification](https://jiajunma.github.io/unipotentrepn/reader.html#thm:nilpotent_isometry)
uses the ranks of powers. For a very even matrix the
[canonical isotropic subspace](https://jiajunma.github.io/unipotentrepn/reader.html#thm:two_orbits)
determines the special orbit and the inducing parabolic class in Counting (2.11).
The [real orbit classification](https://jiajunma.github.io/unipotentrepn/reader.html#thm:real_nilpotent)
identifies the matrix quotient by the full real isometry group with
the signed diagrams. It gives the
[unique integral induction map](https://jiajunma.github.io/unipotentrepn/reader.html#cor:open_map)
on conjugacy classes determined by geometric induction. The
[signature test](https://jiajunma.github.io/unipotentrepn/reader.html#thm:real_shape)
and the [special branch test](https://jiajunma.github.io/unipotentrepn/reader.html#prop:real_at)
decide existence on a given real form. The
[quaternionic painting bijection](https://jiajunma.github.io/unipotentrepn/reader.html#thm:imaginary)
counts orbits on the intersection with the imaginary real Lie algebra.

### Painting and associated cycles

For a dual partition, use
`DualPart.family` for the selected shapes and `DualPart.cycles` for the
extended paintings and their cycles. The original `DualPart.computeAll`
returns the same list with each result wrapped in `some`. Lean proves
that no descent check fails. On every ordinary good-parity orbit,
the [integral cycle](https://jiajunma.github.io/unipotentrepn/reader.html#thm:integral_cycle)
of each input is nonzero, with coefficient one on its support. The two
one-box truncations satisfy [Proposition 11.8](https://jiajunma.github.io/unipotentrepn/reader.html#thm:orthogonal_nonzero).
The [fixed-form bijections](https://jiajunma.github.io/unipotentrepn/reader.html#thm:fixed_form)
recover all markings for quasi-distinguished dual partitions in B, C, D
and the metaplectic case. The [row hypothesis for Lemma 11.10](https://jiajunma.github.io/unipotentrepn/reader.html#thm:tail_recovery)
is automatic there. The [six-row example](https://jiajunma.github.io/unipotentrepn/reader.html#prop:equal_rows)
explains its role outside that range.
For the [quaternionic types](https://jiajunma.github.io/unipotentrepn/reader.html#thm:qfull)
the iterated lift gives every typed signed diagram of the BV shape once.
The computation includes every primitive selection, the non-quasi-distinguished
case and the restriction to each real form.

The project pins Lean and mathlib to v4.37.1. From `lean/`, run
`lake exe cache get` on a fresh checkout, then `lake build`.
Run `lake env lean blueprint/Reader.lean`
to check each blueprint tag, Lean declaration and its axiom dependencies and
write the static reader. The PDF uses the same chapters via
`lean/blueprint/src/print.tex`. Run pdfLaTeX there until references settle.

## Historical Python package

The code below documents the original implementation. Its B to M marking
predates the [correction to the genuine twist](papers/BMSZ_combinatorial_corrections.md).

A Python package for the **combinatorics of unipotent representations of classical groups**.

This package implements algorithms for computing and studying unipotent representations
attached to nilpotent orbits of classical Lie groups, including symplectic groups Sp(2n),
orthogonal groups O(p,q) / SO(p,q), and the metaplectic group Mp(2n).

## Mathematical Background

The theory of unipotent representations connects several areas of representation theory:

- **Nilpotent orbits** are parametrized by partitions satisfying parity conditions depending on the root system type (B, C, D, M).
- **Weyl group representations** of type B_n / C_n / D_n are parametrized by bipartitions (tauL, tauR).
- **Springer correspondence** maps nilpotent orbits to Weyl group representations.
- **DRC diagrams** (dot-r-c diagrams) are combinatorial objects that parametrize unipotent representations; each diagram encodes information about the real form and dual form of the group.
- **Local systems** on nilpotent orbits carry sign data (p, n) recording signatures of the associated real forms.
- **Theta lifting** (Howe duality) relates representations across dual pairs (Sp-O, Mp-O), realized here as inductive algorithms on DRC diagrams and local systems.
- **Barbasch-Vogan duality** is a duality operation on nilpotent orbits implemented via symbols and sign twists.

### Root System Types

| Type | Group | Partition Parity |
|------|-------|-----------------|
| `C` | Sp(2n) - Symplectic group | Odd-sized dual partition, good parity rows are odd |
| `D` | O(2n) - Even orthogonal group | Even-sized partition, good parity rows are odd |
| `B` | O(2n+1) - Odd orthogonal group | Even-sized dual partition, good parity rows are even |
| `M` | Mp(2n) - Metaplectic group | Even-sized partition, good parity rows are even |
| `CS` | Quaternionic symplectic Sp(p,q) | Odd-sized partition |
| `DS` | O* - quaternionic variant | Even-sized partition |

## Package Structure

```
combunipotent/
  __init__.py      # Package exports
  tool.py          # Core utilities: partitions, symbols, Springer correspondence, BV duality
  drc.py           # DRC diagram construction, verification, and display for all types
  LS.py            # Local systems: construction, lifting (theta correspondence), display
  drclift.py       # DRC-LS matching via theta lifting; main testing/verification framework
  lsdrcgraph.py    # Graphviz visualization of LS lifting graphs with DRC packet info
  liftgraph.py     # (Legacy) simpler LS lifting graph visualization
  recursive.py     # Recursive counting of unipotent representations via signature polynomials

tests/
  test_verify_drc.py    # Exhaustive DRC diagram verification (B, B+, B-, C, D, M)
  test_dpart2drcLS.py   # DRC-LS matching via theta lifting (purely even dual partitions)
  test_purelyeven.py    # Purely even induction test (lift_pedrcs path)
  test_LSDRC.py         # DRC-LS matching for general (non-purely-even) partitions

tools/
  lift_graph.py         # CLI tool: generate theta lifting graph diagrams
```

### Module Descriptions

#### `tool.py` - Core Combinatorial Utilities
Fundamental operations on partitions and Weyl group representations:
- Partition operations: `reg_part`, `part_trans` (transpose), `part_size`, `BDcollapse`, `Ccollapse`
- Springer correspondence: `springer_part2repn`, `springer_repn2part`, `springer_part2family`
- Symbol calculus: `repn2symbol`, `symbol2repn`, `symbol2specialsymbol`, `symbol2family`
- Barbasch-Vogan duality: `dualBVW`, `tdualBV`, `tdualLS`, `tdSP`
- W-representation operations: `reg_W_repn`, `W_repn_sgn`, `repn2specialrepn`

#### `drc.py` - DRC Diagram Engine
Construction and manipulation of dot-r-c diagrams:
- Construction: `drc_dgms_C`, `drc_dgms_B`, `drc_dgms_D` (old API); `part2drc`, `dpart2drc` (unified API)
- Display: `str_dgms`, `str_dgms_C`, `str_dgms_B`
- Verification: `verify_drc`, `test_young_drc`, `test_bullets_drc`
- Form computation: `gp_form_C`, `gp_form_D`, `gp_form_B`, `gp_form_M`, `dual_form_C`, `dual_form_D`
- Filling algorithms: `fill_r`, `fill_c`, `fill_rdot` (generic pipeline for all types)
- Springer data: `S_Wrepn_B/C/D/M`, `S_Wrepns_B/C/D/M` (special orbit to coherent family)

#### `LS.py` - Local Systems and Theta Lifting
Local systems on nilpotent orbits and their theta lifts:
- Construction: `LS_C`, `LS_D`, `LS_B`, `LS_M`
- Theta lifting: `lift_D_C`, `lift_C_D`, `lift_B_M`, `lift_M_B` (and irreducible versions)
- Character twists: `char_twist_D`, `char_twist_B`, `_char_twist_C`, `_char_twist_M`
- Display: `str_LS`, `str_row_irr_LR`, `sign_LS`
- Unified API: `part2LS`

#### `drclift.py` - DRC-LS Matching and Theta Lifting Framework
The main verification and computation framework, matching DRC diagrams with local systems via theta lifting:
- DRC lifting: `lift_drc_D_C`, `lift_drc_C_D`, `lift_drc_M_B`, `lift_extdrc_B_M`
- Shape twisting: `twist_sp2nsp`, `twist_nsp2sp`, `twist_C_nonspecial`, `twist_M_nonspecial`
- Descent: `descent_drc`
- Testing: `test_LSDRC`, `test_dpart2drcLS`, `test_purelyeven`
- Packet display: `strLSpacket`, `getLSpacket`

#### `recursive.py` - Signature Polynomial Counting
Counting unipotent representations using recursive formulas with signature polynomials in p, q:
- `countB`, `countC`, `countD`, `countM`, `countCS`, `countDS`
- Returns (DD, RC, SS) triples tracking signature patterns
- Unified API: `countunip(partition, rtype)`

#### `lsdrcgraph.py` - Visualization
Generates Graphviz digraphs showing the theta lifting tree with DRC packet annotations.

## Data Structures

### Partitions
Partitions are represented as tuples of positive integers in decreasing order:
```python
part = (5, 3, 3, 1)  # partition of 12
```

### Weyl Group Representations (Bipartitions)
A W_n representation is a pair of partitions `(tauL, tauR)`:
```python
tau = ((3, 1), (2,))  # bipartition representing a W_n-representation
```

### DRC Diagrams
A DRC diagram is a pair `(drcL, drcR)` of tuples of strings. Each string represents a column:
- `*` (dot) - complex parameter
- `r` - real parameter (type 1)
- `s` - real parameter (type 2, dual to r)
- `c` - compact parameter
- `d` - discrete parameter (dual to c)

```python
drc = (('**rc', '*r', '*'), ('**s', '*', '*'))
# Display:
# . . . | . . .
# . r   | .
# r     | .
# c     |
```

### Local Systems
An irreducible local system is a tuple of (p, n) pairs:
```python
irr_s = ((2, 1), (0, 0), (1, 0))  # rows of lengths 1, 2, 3
```
A local system is a `FrozenMultiset` of irreducible local systems.

### Symbols
Symbols are pairs of sorted integer sequences used in the Springer correspondence:
```python
sym = ((0, 2, 4), (1, 3))  # symbol for type C
```

## Tutorials

See the Jupyter notebooks for interactive examples:
- [`tutor.ipynb`](tutor.ipynb) - Basic tutorial on DRC diagrams and local systems
- [`tutorial-twists.ipynb`](tutorial-twists.ipynb) - Character twists and non-special shapes
- [`test_unip_BM.ipynb`](test_unip_BM.ipynb) - Testing for types B and M
- [`Recursive.ipynb`](Recursive.ipynb) - Recursive counting formulas
- [`Package_document.ipynb`](Package_document.ipynb) - Package documentation examples

## Installation

```bash
pip install multiset graphviz sympy rich
```

The package requires:
- `multiset` - for FrozenMultiset (used as the local system container)
- `graphviz` - for visualization of lifting graphs
- `sympy` - for polynomial ring operations in recursive counting
- `rich` - for formatted console output

## Usage

```python
from combunipotent import *

# Compute DRC diagrams for a type C partition
drcs = dpart2drc((5, 3, 3, 1), rtype='C')

# Compute local systems
LSs = part2LS((4, 2, 2), rtype='C')

# Count unipotent representations
count = countunip((4, 2), rtype='D')

# Barbasch-Vogan duality
dual = dualBVW((5, 3, 1), rtype='C', partrc='c')

# Generate lifting graph visualization
svg = gen_lift_graph((5, 3, 3, 1), rtype='C')
```

## Command-Line Tools

### lift_graph.py

Generate theta lifting graph diagrams from the command line:

```bash
# Type C partition (5,5,2,2), output PDF
python3 tools/lift_graph.py 5,5,2,2 -t C

# Type M partition, output SVG
python3 tools/lift_graph.py 2,2,2,2,1,1 -t M -f svg

# Custom output filename
python3 tools/lift_graph.py 6,4,2,2 -t D -o my_graph

# Also print all DRC diagrams
python3 tools/lift_graph.py 5,5,2,2 -t C --print-drc
```

Options:
- `-t {B,C,D,M}` : root system type (required)
- `-f {pdf,svg,png}` : output format (default: pdf)
- `-o NAME` : output filename without extension (default: lift_tree)
- `--print-drc` : also print all DRC diagrams to stdout

## Testing

Automated tests are in the `tests/` directory. Run from the project root:

```bash
# Run all tests
python3 tests/test_verify_drc.py
python3 tests/test_dpart2drcLS.py
python3 tests/test_purelyeven.py
python3 tests/test_LSDRC.py

# Run DRC verification with larger partitions
python3 tests/test_verify_drc.py --max-size 24
```

### test_verify_drc.py

Exhaustively tests `verify_drc(drc, rtype)` for every DRC diagram produced by
`dpart2drc`. Covers types C, D, M (plain), B (plain), and B+/B- (extended DRC
with split/make roundtrip). Enumerates all valid purely-even dual partitions
up to `--max-size`.

| Type | Dual partition constraint | Total parity |
|------|--------------------------|-------------|
| C | all parts odd | odd |
| D | all parts odd | even |
| B / B+ / B- | all parts even | even |
| M | all parts even | even |

### test_dpart2drcLS.py

Tests DRC-LS matching for purely even dual partitions via `test_dpart2drcLS()`.
Verifies that theta lifting produces exactly the same DRC and LS sets as the
definition. Covers types C, D, B, M (56 test cases).

### test_purelyeven.py

Tests the purely even induction path via `test_purelyeven()`, which uses the
`lift_pedrcs` code path. Covers types C, D, M (17 test cases).

### test_LSDRC.py

Tests DRC-LS matching for general (non-purely-even) partitions via `test_LSDRC()`.
Covers types C, D, B, M (19 test cases).

## References

The mathematical foundations are based on the theory of:
- Arthur-Barbasch-Vogan parametrization of unipotent representations
- Springer correspondence for classical groups
- Howe's theta correspondence (dual pair lifting)
- Lusztig's symbols and special representations

## License

Research software by Jiajun Ma.

See the [GitHub repository](https://github.com/jiajunma/unipotentrepn) for updates.

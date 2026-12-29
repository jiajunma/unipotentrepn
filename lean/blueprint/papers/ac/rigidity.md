# Recovering a simple module from a line on one open orbit

[AC companion](README.md) · [#446](https://github.com/jiajunma/unipotentrepn/issues/446) · [#445](https://github.com/jiajunma/unipotentrepn/issues/445) · [JAMS 5.3](https://doi.org/10.1090/jams/1082) · [Comparison with the classification problem in Losev–Yu](https://arxiv.org/abs/2309.11191) · [Two-coordinate saturation](annihilator.md#p4-two-normalizing-coordinates-inside-the-ideal)

For the good parameters of the six classical groups use the modules and filtrations of [OF1–OF4](half-trace.md). Let $F$ be one signed orbit in the top stratum and let $d=\dim F$. Assume
$$
        \overline F-F\text{ is empty or has dimension at most }d-2.
 \tag{OR}
$$
The hypothesis concerns only this orbit. It is imposed inside the **compact slice**.

* A simple pair module with a nonzero coefficient at $F$ has exactly one admissible line there and no other top coefficient.
* Two simple pair modules having a common admissible line at $F$ are isomorphic.

We prove this by constructing a submodule in an arbitrary module, then in a direct sum. The proof uses only homogeneous submodules of a Rees module, two polynomial denominators and ordinary finite-dimensional stabilization. In particular no existence theorem for quantizations of bundles is needed.

## OR1. Lifting the kernel of a quotient

Let $M$ be finitely generated and killed by $I_\lambda$. Write $U_t$ for the PBW Rees algebra and
$$
                 L_0=\bigoplus_j t^j M_j\subset M[t,t^{-1}]
$$
for the Rees module of a good compact-stable filtration. Write $P_0=L_0/tL_0$ and take a **homogeneous** $K$-equivariant quotient onto a line bundle
$$
                      q_0:P_0|_F\twoheadrightarrow T.
$$
Here homogeneous means equivariant also for the grading torus of OF4. We will construct a pair submodule $N\subset M$ whose filtration induced by $M$ has graded image on the top equal to $\ker q_0$ at $F$ and to all of $P_0$ at the other top orbits.

For a graded object write $T[i]$ for the shift increasing degrees by $i$. We inductively construct graded, $K$-stable $U_t$-modules $L_i$ and quotients
$$
 \begin{gathered}
      tL_i\subseteq L_{i+1}\subseteq L_i,\qquad
      P_i=L_i/tL_i,\qquad q_i:P_i|_F\twoheadrightarrow T[i].
 \end{gathered}
$$
In particular $t^iL_0\subseteq L_i\subseteq L_0$. Each $L_i$ is finite over $U_t$ by [P2](annihilator.md#p2-the-actual-special-fibre), so gives another good filtration on the very same $M$. To see this directly read its degree $j$ as $t^j$ times a subspace of $M$. Multiplication by $t$ gives nesting, the two inclusions give exhaustivity and a lower bound, and finitely many homogeneous generators imply the good recurrence of [B2](cycles.md#b2-good-filtrations-and-the-symbol-module).

Given $q_i$, let $L_{i+1}$ consist of all elements of $L_i$ whose classes restrict into $\ker q_i$ on the **entire** $F$. These are the kernel of the map into sections of $T[i]$ given by restriction and projection. This is a graded submodule as required, since the action on sections factors through the commutative special fibre. The module
$$
                   D_i=L_i/L_{i+1}\subseteq\Gamma(F,T[i])
$$
is finite over the polynomial ring, is killed by the ideal of $\overline F$ and has no nonzero elements supported on the boundary. Its restriction to $F$ identifies with the whole line $T[i]$. On a principal open in $\overline F$ contained in $F$ the restrictions of the generators span, by the quotient on the bundle. A relation which is zero on such an open holds in the localized image. Indeed multiplying the representing global section by the defining function makes it zero also off the open, and vanishing on all points detects zero. Principal opens of this kind cover the orbit. On any other top orbit $D_i$ vanishes, since $F$ is closed within the top.

We have a four-term exact sequence of symbol modules
$$
       0\longrightarrow D_i[1]\xrightarrow{\ t\ }P_{i+1}
        \longrightarrow P_i\longrightarrow D_i\longrightarrow0 .
 \tag{OR1}
$$
The first map multiplies a representative by $t$ and reduces modulo $tL_{i+1}$. Its injectivity follows from regularity of $t$ on $L_i$. For the middle assertion the inverse image of zero in $L_{i+1}$ is exactly $tL_i$. The last assertion is the definition of $D_i$. On the top the sequence restricts exactly by localization, since all terms there already live on the reduced stratum by OF1. The resulting bundles have equivariant maps of constant rank on each orbit. By [OF4](half-trace.md#of4-splitting-with-the-grading-retained) there is a homogeneous equivariant retraction of the first arrow on $F$. Choose that retraction for $q_{i+1}$, using $D_i[1]|_F=T[i+1]$. This completes the induction. Its two important consequences are as follows.

1. Multiplication by $t$ induces injections $D_i[1]\hookrightarrow D_{i+1}$. Under the section inclusions these are the identity after aligning the degrees, by the defining retraction on $F$.
2. The kernel of $q_{i+1}$ maps isomorphically onto the kernel of $q_i$ over $F$ by (OR1). At all other top orbits the map $P_{i+1}\to P_i$ is an isomorphism. Thus the image of $P_i\to P_0$ for every $i\ge1$ is precisely the desired subbundle on the top.

## OR2. Why the increasing sequence stops

Forget the shifts in the first consequence for a moment. All $D_i$ form an increasing sequence inside the same space of sections of $T$. Let $R=\mathbf C[\overline F]$ and $J\subset R$ the homogeneous ideal of the boundary, with $J=R$ for empty boundary. For every $v\in D_i$ we have $J^b v\subset D_0$ for some $b$. Indeed $D_i/D_0$ is finite and vanishes on $F$, so a power of $J$ kills this quotient by the Nullstellensatz. We give the full finiteness argument since finite generation of the individual $D_i$ alone would not imply stabilization.

If $J=R$ there is nothing to prove. Otherwise $\overline F$ is a reduced cone with all components of dimension $d$, since the group is transitive on the dense open orbit and has finitely many components. Apply the [coordinate choice of P4](annihilator.md#p4-two-normalizing-coordinates-inside-the-ideal) to $R,J$. Explicitly choose homogeneous $p_1,\ldots,p_d$ cutting the dimension successively to zero. The first two can be chosen in $J$ by (OR), avoiding every current component of largest dimension. The common zero set is then the origin and the finite monomial reduction gives a finite extension
$$
             A=\mathbf C[p_1,\ldots,p_d]\ \subseteq R .
$$
On every component the $p_i$ are algebraically independent by the dimension test after finite extension. In particular $A$ is a polynomial ring and a nonzero element cannot vanish identically on any component. Thus every $D_i$, as a submodule of sections of $T$ on a reduced orbit, is torsion free over $A$. A section killed by such an element vanishes on a dense open of each component, hence everywhere by local trivializations. This works without a connectedness condition.

Put $p=p_1$ and $q=p_2$. Embed the finite torsion-free $A$-module $D_0$ in a finite free module $A^m$ by taking a basis over the fraction field and clearing denominators. Extend this embedding to $v\in D_i$ by taking the coordinates of $p^b v$ and dividing by $p^b$. These are independent of $b$ once it is sufficiently large. They are also the coordinates of $q^b v$ divided by $q^b$, by multiplying across. Since $p,q$ are distinct prime variables the coordinates lie in $A$. Torsion freeness gives injectivity, and common exponents give linearity and compatibility. Hence all the $D_i$ embed compatibly into the same $A^m$. Noetherianity proves stabilization. Compare [the two-coordinate extension](../../../CombUnipotent/AC/CoordinateExtension.lean).

Restoring the shifts gives an integer $r\ge0$ with
$$
                 L_{j+1}=t L_j + L_{j+2}\qquad (j\ge r).
 \tag{OR2}
$$
This is the only use of (OR). More generally the rest of the proof applies whenever the section images in OR1 stabilize for the chosen succession of projections.

## OR3. Producing the submodule

Let $L_\infty=\bigcap_i L_i$. For $a\in L_0$ we have
$$
              t a\in L_\infty\quad\Longrightarrow\quad a\in L_\infty .
$$
Indeed start with $a\in L_0$. If $a\in L_i$ then its class in $D_i$ maps to zero in $D_{i+1}$ by the hypothesis. The injection of OR1 gives $a\in L_{i+1}$. Thus $L_\infty\cap tL_0=tL_\infty$.

Equation (OR2) implies
$$
                      L_{r+1}=tL_r+L_\infty .
$$
For every $j>r+1$, successive substitution gives $L_{r+1}=tL_r+L_j$, using $L_i\subseteq L_r$ for $i\ge r$. In any fixed degree the spaces $(L_j)_a$ are decreasing subspaces of the **finite-dimensional** $(L_0)_a$. They stabilize at $(L_\infty)_a$. This proves the equality degree by degree. In particular the image of $L_\infty$ in $P_0$ is exactly the image of $L_{r+1}$, and hence has the prescribed restriction of OR1.

Let $N$ be the union over $a$ of the subspaces $\{v\in M:t^a v\in L_\infty\}$. These are nested. Stability under $tX$ for Lie letters and under $K$ makes $N$ a pair submodule. For $v\in N\cap M_a$ some sufficiently large power of $t$ takes $t^av$ into $L_\infty$. The preceding cancellation puts $t^av$ itself there. Thus $L_\infty$ is the **induced** Rees module of $N$, and its image modulo $t$ in $P_0$ is its associated graded. This proves the lifting assertion of OR1.

## OR4. Simplicity and uniqueness

Suppose now that $M$ is simple with a nonzero coefficient at $F$. Choose one line quotient by OF4. The submodule just constructed cannot be all of $M$ since its symbol image misses this quotient. Hence it is zero. The image assertion shows $\ker q_0=0$ and every other top coefficient zero. Since OF1 identifies the coefficient with the actual fibre, this proves the first claim.

Now take two simples $M,M'$ sharing an admissible line at $F$. Both have only this one line by the first claim. Choose filtrations and shift one by an integer so the two lines agree as **graded** equivariant bundles, using OF4. Apply OR1–OR3 to the direct sum and to the difference map from the two lines onto their common value. The lifted submodule has diagonal graded image on $F$. Each of its projections to $M,M'$ is nonzero because the composition on the graded fibre is nonzero. Both projections are surjective by simplicity. A nonzero kernel for either would contain the whole other simple summand. Together with surjectivity this would give the entire direct sum, contrary to the proper diagonal image with the induced filtration. Thus both projections are isomorphisms.

The same reasoning gives a local-to-global statement even when $M$ is not simple. A homogeneous line quotient on any orbit satisfying (OR) lifts to a pair quotient which is simple. Its only coefficient is that line by OR3, strictness of the induced sequence and OF1. Every nonzero subquotient has positive rank sum by HC4, so no proper nonzero submodule of this quotient can exist. Two quotients realizing the same line are isomorphic by the preceding proof.

For [#446](https://github.com/jiajunma/unipotentrepn/issues/446) take `BMSZ.AC.OpenFibre.delay_line`, `stabilize_sections`, `lift_kernel` and `rigid_datum`. The proof is entirely within the given module and its direct sums. In codimension one two relatively prime denominators need not exist. For example the increasing modules $z^{-i}\mathbf C[z]\subset\mathbf C[z,z^{-1}]$ have the same line on $z\ne0$ and never stabilize. Extending the proof there requires more than finite generation of each stage.

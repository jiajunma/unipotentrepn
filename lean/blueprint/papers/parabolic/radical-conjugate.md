# The compact orbit in the normalized derivative

[JAMS Proposition 9.5](https://github.com/jiajunma/unipotentrepn/issues/689) ·
[The two forward curves](radical-forward.md) ·
[The orthonormal basis](radical-orthonormal.md)

## J105. One derivative of the original ambient path

Use the matrix homomorphism $\rho$ from J103. Suppose
$\rho(g(t))$ has real derivative $A$ at zero entrywise.
For any two fixed complex matrices $L,R$ of the same finite size,
the entrywise derivative of $L\rho(g(t))R$ is $LAR$.
Indeed each entry of a constant matrix has derivative zero.
The product rule applied to the two factors on the left gives
$0\rho(g(0))+LA=LA$ and the second application gives
$(LA)R+(L\rho(g(0)))0=LAR$. Each use of the product rule here is
a finite sum of scalar product rules. Take $L=\rho(k^{-1})$,
$R=\rho(k)$ for any fixed $k$ in the compact subgroup. The
homomorphism property identifies this curve with
$\rho(k^{-1}g(t)k)$, so J104 applies with $B=LAR$.

## J106. Move the compact variable onto the trace matrix

Write $D_N=\sum_i(N_i N_i^\dagger-N_i^\dagger N_i)$ and put
$D(k)=\rho(k)D_N\rho(k^{-1})$. For any square matrices
$L,A,R,D$ we have
$$
 \operatorname{tr}((LAR)D)
 =\operatorname{tr}(L((AR)D))
 =\operatorname{tr}(((AR)D)L)
 =\operatorname{tr}(A(RDL)).
$$
The equalities use associativity and cyclicity of the finite trace.
In particular the half trace in J104 becomes
$\tfrac12\operatorname{Re}\operatorname{tr}(A D(k))$.
For $h,k$ in the compact subgroup, multiplication and inversion give
$D(hk)=\rho(h)D(k)\rho(h^{-1})$. If $h$ lies in the kernel of $\rho$,
then $\rho(h^{-1})=1$ by applying $\rho$ to $hh^{-1}=1$, so
$D(hk)=D(k)$. These are assertions on the coefficient only. No
identification of the actions on section values follows.

Choose the same frame and decomposition as in J104. For an arbitrary
section, evaluation point $k$, path and factorization satisfying the
remaining hypotheses there, use J105 to supply the derivative of the
conjugated path. Substituting the trace identity gives
$$
 f_z(k)=u+\left(w+
 \tfrac12\operatorname{Re}\operatorname{tr}(A D(k))f_y(k)\right).
$$
The same $A$ works for every compact point for which the hypotheses
hold. The argument includes zero matrix size and the empty radical
frame, when the trace contribution is zero. It still requires the
factorization, the two original forward derivatives, the three
section jets, the Levi law and continuity of the normalized operator
at the compact velocity. The weak associated cycle comparison is
separate.

[Quotient evaluation](radical-evaluation.md) gives continuity on the full inducing space.

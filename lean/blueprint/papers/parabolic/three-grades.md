# The two coordinates of the one-plane radical

[JAMS A-9.5 #689](https://github.com/jiajunma/unipotentrepn/issues/689) ·
[The triangular measure](triangular-haar.md) ·
[The real determinant convention](modulus-comparison.md)

## Products and the commutator

Use the finite defining matrix space over $\mathbf C$ as a real vector
space. Label the three blocks $W,V',W^\vee$ by $1,0,-1$ respectively.
For a level function $\lambda$ with these values call a matrix homogeneous
of degree $d$ if its $ij$ entry vanishes unless
$\lambda(i)-\lambda(j)=d$. Products add degrees. Indeed a nonzero
summand through $k$ in the $ij$ entry requires both differences and
they add to the displayed one. All matrices of degree greater than
two are zero. A matrix of both degrees one and two is zero. The
conditions on individual entries are stable under zero, addition,
subtraction and real scalar multiplication.

Let $\sharp$ be the real linear form transpose reversing products and
fixing the identity. Let $C$ be the real linear operation of conjugating
by the antilinear real or quaternionic structure, preserving products
and the identity. Use $E$ and $Z$ for the real subspaces of matrices
in degrees one and two respectively satisfying $X^\sharp=-X$ and
$C(X)=X$. These linear conditions are closed under sums and real
scalar multiples. For $x,y\in E$, put
$$
                      p(x,y)=\tfrac12(xy-yx).
$$
This is of degree two. Applying $\sharp$ reverses the products and
the two minus signs cancel, giving $-p(x,y)$. Applying $C$ fixes
both products. Hence $p(x,y)\in Z$. The correction is continuous
by multiplication, subtraction and constant real scalar multiplication
followed by corestriction. If the middle block is absent, $E=0$
but the corner block still has degree two.

## The polynomial chart

For $x\in E$, $u\in Z$ write
$$
                 n(x,u)=1+x+u+\tfrac12 x^2.
$$
Every product between degrees one and two in either order vanishes.
So do products of two corner terms and triple products of degree one.
Thus $A=n(x,u)-1=x+u+x^2/2$ has square $x^2$, and
$A-A^2/2=x+u$. The degree decomposition is unique. Indeed equality
$x+u=y+v$ makes $x-y=v-u$ a matrix of both degrees, hence zero.
The chart is consequently injective. Moreover conjugation by $C$
fixes $n(x,u)$ and $n(x,u)^\sharp=n(-x,-u)$, since transposition
reverses the square and negates each degree-one matrix.

Multiply two chart matrices. After the two linear terms the surviving
degree-two part is $u+v+x^2/2+xy+y^2/2$. Since
$(x+y)^2=x^2+xy+yx+y^2$, we obtain
$$
         n(x,u)n(y,v)=n(x+y,u+p(x,y)+v).
$$
The coordinate law is the existing radical layer with addition as
base. The zero pair is a unit and negation is a two-sided inverse,
since both $p(x,-x)$ and $p(-x,x)$ vanish. Associativity follows
by injectivity of the chart and associativity of matrix multiplication.
In particular transposition gives the group inverse and the polynomial
matrices preserve the form. These identities do not assert that every
element in an arbitrary ambient group belongs to this chart.

## Translation of the measure

Take additive Haar measures on $E$ and $Z$, with the usual Borel
structures. For any fixed $x$ both translations by $x$ preserve the
additive measure of $E$ by left invariance and commutativity. For a
fixed $x$ consider the two maps $y\mapsto p(x,y)$ and
$y\mapsto p(y,x)$ separately. The inclusion of $y$ in the
matrix space and the constant map with value $x$ are continuous.
Multiply these matrices in the two orders, take the difference
in the indicated order and multiply by the fixed real number
$1/2$. For each map the closure hypothesis gives a continuous
corestriction to $Z$, hence a Borel measurable map. The left
translation lemma uses just the first section and additive left
invariance. The right translation lemma uses just the second
section and additive right invariance. Together they give the two
product measure identities without requiring joint measurability.
This includes zero-dimensional spaces. It requires neither a
normalization of the two Haar measures nor an integral of a signed
test function. Identifying the real form and transpose in each family,
proving surjectivity onto the radical, lifting the chart to a cover
and computing the Levi determinant in the actual parabolic remain
separate applications.

The [upper isometry equations](matrix-radical.md) give a converse under the stated grade preservation hypotheses, and the pushed measure in matrix space is invariant on both sides.

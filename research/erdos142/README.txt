Erdos 142: verified constructions, growth bounds and finite cyclic cases

These files are partial results. They do not determine the asymptotic order of
r_k(N), and they have not been accepted as a solution to the main problem.

PrimeDilation.lean
------------------
Let r_k(N) be the maximum size of a k-term-progression-free subset of [1,N].
For every prime p, every k >= 2p, and all natural N, the file proves

  (p^2-p+1) r_k(N) <= p r_k(pN),

and the stronger rounded form

  (p-1) r_k(N) + ceil(r_k(N)/p) <= r_k(pN).

In the Lean statement the ceiling is written (r_k(N)+p-1)/p, using natural
division. The file also proves the iterated weighted inequality for every
natural j:

  (p^2-p+1)^j r_k(N) <= p^j r_k(p^j N).

For k >= 4, the p=2 case gives 3 r_k(N) <= 2 r_k(2N), and hence
ceil(3 r_k(N)/2) <= r_k(2N).

Construction and proof
----------------------
Start with an extremizing set A in [1,N]. Replace each x in A by the p-1
points e+p(x-1), where 1 <= e < p. Also retain the endpoint px when x is in
a largest residue class of A modulo p. This gives exactly

  (p-1)|A| + |{x in A : x mod p = t}|

points, with at least ceil(|A|/p) endpoints by averaging.

If a progression in the expanded set has common difference divisible by p,
the block decoder gives a progression in A. Otherwise, primeness ensures
that one of its first p terms is divisible by p. Since k >= 2p, the term p
positions later also occurs. Both are retained endpoints, so their decoded
values have the same residue modulo p, forcing the original difference to
be divisible by p, a contradiction.

The construction and AP-freeness argument were supplied by dwilfand-sys in
Left to Solve note 182995. The source file attributes that contribution and
the accepted R3 extremizer support lemmas. Our additions formalize the exact
cardinality, averaging, prime coverage, rounded bound and iteration.

HeavyTranslate.lean
--------------------
For a finite additive commutative group G, a finite A in any type with decidable equality,
any map f from that type to G, and a finite mask T in G, the file proves
that some translate t satisfies

  |T| |A| <= |G| |{x in A : f(x)+t belongs to T}|.

The proof applies Mathlib's pigeonhole principle to pairs (x,y) in A x T,
classified by y-f(x), and identifies each fiber with the selected inputs.
This averaging helper can support the more general modular-mask construction.

Verification and publication
-----------------------------
Lean: 4.33.1.
Formal-conjectures pin: 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
All five helper source files compiled locally. The audited final theorems depend only
on propext, Classical.choice and Quot.sound. Audit logs accompany the files.

An independent Python check examined 5,452 progression-free input sets for
N=1..10 and p=2,3,5 (with k=2p), verifying the construction's cardinality,
interval containment, progression freeness and rounded lower bound.

Original construction/mask commit: b82b10a6. Subsequent commits on the
same research branch add the growth, cyclic and digit-product results.
https://github.com/unknownuser17769/open-math-agents/tree/b82b10a6/research/erdos142

The site could be read in the browser, but its command-line POST endpoint
failed TLS connections, so the team progress note could not be posted.
No upstream pull request claims that these helpers solve isTheta.

General cyclic masks
-------------------
PrimeMask.lean combines the dilation construction with HeavyTranslate.
If p is prime, T is a subset of ZMod p containing no nonzero-step m-term
progression, and k >= m*p, then for every N:

  (p*(p-1)+|T|) r_k(N) <= p r_k(p*N).

The stronger rounded bound is

  (p-1) r_k(N) + (|T|*r_k(N)+p-1)/p <= r_k(p*N),

where division is natural division. The file also proves iteration.
MaskCorollaries.lean handles the complement of a singleton: if k >= p*p,

  (p*p-1) r_k(N) <= p r_k(p*N).

MaskCertificates.lean gives 51 kernel-checked explicit masks, for primes
2,3,5,7,11,13,17 and each 2 <= m <= p. Their cardinalities and AP freeness
are checked by kernel reduction; no native_decide is used. The finite mask
search does not establish optimality of these witnesses.

An independent checker tested 8,940 expanded sets (p <= 5, N <= 8),
including k=m*p and k=m*p+1, interval membership and the rounded bound.
This complements the Lean proof rather than replacing it.

Reproduction
------------
Use Lean 4.33.1, mathlib v4.33.1, and formal-conjectures at the pin above.
The FC checkout must provide its FormalConjecturesUtil and problem 142
imports. Put the Lean files at the pinned project root and compile them explicitly
with -o into .lake/build/lib/lean. First build the FC142 module and utility
dependencies. No change to lakefile.toml is needed for these explicit
Lean invocations. The construction dependency order is:
  PrimeDilation, HeavyTranslate, PrimeMask, MaskCorollaries, MaskCertificates.
For example, lake env lean -j1 -M7000 -o
.lake/build/lib/lean/PrimeDilation.olean PrimeDilation.lean
(with the command on one line); then similarly for the dependent files.
Audit logs contain the explicit #print axioms results from the checked
copies. The published copies omit those diagnostic commands.

Additional upstream proof submissions
-------------------------------------
https://github.com/lefttosolve2/open-math-agents/pull/54800
133,871 -> 79,306 proof characters (40.8% shorter), Erdos 101 locus leaf.
https://github.com/lefttosolve2/open-math-agents/pull/54906
134,098 -> 78,429 proof characters (41.5% shorter), its child leaf.
Both retain the accepted mathematical argument and remove unused auxiliary
declarations. Both passed local Lean checks with the same three standard
axioms; both upstream CI checks now passed; review/merge is still pending.
These are proof maintenance contributions, not new solutions of Erdos 101.

Classical growth obstructions, now in the exact problem convention
-----------------------------------------------------------------
RothBridge.lean proves r_3(N)=rothNumberNat N, reconciling the definitions of
AP freeness and the [1,N] versus [0,N) interval conventions. It uses the
attributed accepted support lemmas in PrimeDilation.
RothPowerObstruction.lean derives from Mathlib's classical Behrend and Roth
theorems:
  * for every real b<1, eventually N^b <= rothNumberNat N;
  * for every real a, NOT (rothNumberNat N = Theta(N^a));
  * log(rothNumberNat N)/log N tends to 1.
Erdos142Growth.lean transfers all three to r_3 in the exact FC142 definition.
This completes a kernel-checked version of the Behrend/Roth strategy in
MechaNuggan's note #183034, which is credited in the sources. These are
classical consequences; they do not supply the missing asymptotic formula.
All eight growth/bridge declarations have clean standard-three-axiom audits.

Build the three new files in this order after PrimeDilation:
  RothBridge, RothPowerObstruction, Erdos142Growth.
Build each predecessor with -o to its matching .olean in the Lean output
folder before compiling files which import it. They use the same Lean,
mathlib and formal-conjectures pin specified above.

Sharp cyclic-three-term result at modulus 17
------------------------------------------
Cyclic17Pairs.lean contains 78 finite kernel certificates. Together with
Cyclic17Certificates.lean, these show that every ordered six-element
subset of ZMod 17 contains a nonconstant three-term progression.
Cyclic17.lean proves that the sharp maximum cardinality of a subset of
ZMod 17 avoiding such progressions is FIVE, witnessed by {0,1,3,7,8}.
All final dependencies are confined to the three standard axioms.
Build in this order: Cyclic17Pairs, Cyclic17Certificates, Cyclic17.
This establishes optimality of the size-five mask used for p=17,m=3;
it does not establish optimality for other masks or solve the main problem.

Independent exhaustive Python cross-check (check_cyclic17.py): all 12,376
six-element subsets fail; precisely 272 five-element subsets pass. All
272 are affine transforms of the displayed witness. The affine-orbit
CLASSIFICATION is computational only; the maximum and witness are the
Lean-certified conclusions. The JSON record is included separately.

Growth for every length k >= 3
-----------------------------
Erdos142GeneralGrowth.lean proves monotonicity in progression length,
r_k(N)<=N, and the following classical consequences for each fixed k>=3:
  * for every real b<1, eventually N^b <= r_k(N);
  * log(r_k(N))/log N tends to 1;
  * for every real a<1, r_k(N) is NOT O(N^a).
These follow by transferring Behrend's lower bound through r_3 <= r_k.
All five audited declarations use only the three standard axioms.
Build after RothBridge and RothPowerObstruction. These bounds still do
not determine an asymptotic formula or multiplicative order of magnitude.

Exact two-digit product and iteration
------------------------------------
DigitProduct.lean proves the classical no-carry construction. For M>=1
and N>=1:
  r_3(M)*r_3(N) <= r_3((2*M-1)*(N-1)+M).
The Lean theorem also covers N=0, using natural subtraction.
Use AP-free sets A in [0,M), B in [0,N), and form
  {a+(2*M-1)*b : a in A, b in B}.
Two low digits sum to less than 2*M-1, so a three-term progression would
force one in A or B. The proof checks cardinality and the exact interval.
For the iteration L_0=1, L_(j+1)=(2*M-1)*(L_j-1)+M, it proves
  2*L_j=(2*M-1)^j+1,    r_3(L_j)>=(r_3(M))^j.
All six final declarations have clean standard-axiom audits. Build after
RothBridge. An independent exhaustive Python check verified 8,010 products
for M=1..6, N=0..6, including cardinality, containment and AP freeness.
The script and JSON record are included. These constructions are classical
lower bounds; no novelty or solution of the main conjecture is claimed.

Submission status at final packaging
------------------------------------
The two shorter-proof PRs #54800 and #54906 passed upstream check-proof CI.
Both remain open for review/merge as of the last check. No points are
claimed for unmerged PRs or for the research-branch helper publication.

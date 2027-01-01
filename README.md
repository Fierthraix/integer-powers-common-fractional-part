# Exactly which integer powers can share a nonzero fractional part?

**31 December 2026 · arithmetic claim 12 · local Lean proof**

[Varun Vejalla's MSE question](https://math.stackexchange.com/questions/4737448/real-number-x-such-that-xn-is-constant-for-all-n-in-s) asks for the exponent sets. [Western Number Theory 2023, problem 023:16, p. 7](https://westcoastnumbertheory.org/wp-content/uploads/2024/12/problem-session-2023.pdf#page=7) asks for the bases. The four triples were known to Vejalla, Gerry Myerson and Peter Košinár, as recorded there. A targeted search for further work did not reveal a general exhaustion result. Priority is unverified.

## Exact results

Let $S$ be any subset of the nonzero integers. Fractional part means $t-\lfloor t\rfloor$ for all real $t$, including negative values. A base must be real and nonzero.

* [Mixed.classification](Classification.lean) proves that there exists a base $x$ for which all $x^s$, $s\in S$, have a common nonzero fractional part if and only if $|S|\le2$ or $S$ appears below. This includes the empty set and excludes infinite solutions.
* [Mixed.all_bases](AllBases.lean) gives every witnessing base for $|S|>2$. Write $y=x^d$ for the same nonzero integer $d$ that multiplies the exponents.

| $S$ | Necessary and sufficient condition |
|---|---|
| $d\{-1,1,2\}$ | $y^2=y+1$, either real root |
| $d\{-4,1,3\}$ | $y>1$ and $y^3=y+1$ |
| $d\{-9,4,5\}$ | $y>1$ and $y^3=y+1$ |
| $d\{-5,2,3\}$ | $y>1$ and $y^3=y^2+1$ |

The exact logical definitions are in [MixedReduction.lean](MixedReduction.lean) and [BaseRoots.lean](BaseRoots.lean). See the [elaborated statements](examples.txt).

## Proof and checks

[MixedPowers.md](MixedPowers.md) contains a mathematical derivation. The Lean proof uses a shorter way to identify the algebraic units after the degree bound. On a primitive mixed triple the positive powers differ by exactly one in absolute value. The monic minimal polynomial has degree at most three, takes values $\pm1$ at 0 and 1, and divides 3 up to sign at $-1$. For a cubic the other two conjugates form a nonreal conjugate pair. Thus evaluation at an integer $j$ has the sign of $j-x$. These constraints identify the possibilities by their integral coefficients. See [CubicSign.lean](CubicSign.lean), [Signature.lean](Signature.lean), [Shape.lean](Shape.lean) and [Candidates.lean](Candidates.lean).

Monotonicity identifies four positive exponent pairs. Exact power identities determine the negative exponent. [Coordinates.lean](Coordinates.lean) and [Inside.lean](Inside.lean) dispose of the negative reciprocal cases by integral recurrences, without a search bound. [Necessity.lean](Necessity.lean) handles arbitrary sets by the three-positive-power theorem and sign reversal. [PairsExist.lean](PairsExist.lean) and [Classification.lean](Classification.lean) construct witnesses by continuity and real powers.

An independent reviewer checked the signs, the scope of the formal set classification, the coefficient argument and the expected fixed-base conditions. A separate exact arithmetic check [signed.py](signed.py) reproduces [signed.log](signed.log). Its bounded scan is independent of the Lean proof.

## Reproduction

Replay in the extracted folder with Lean 4.36.0 at 611c117b and [Mathlib fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) from [Lean Pool fe4ae180](https://github.com/LeanPool/lean-pool/tree/fe4ae180880786344abaeff253be34ce33a7915b).

    sha256sum -c SHA256SUMS.txt
    bash verify.sh

The default uses the local read-only toolchain. Elsewhere set LEAN_BIN and MATHLIB_LEAN_PATH as in [lean.sh](lean.sh). [verify.sh](verify.sh) compiles sequentially into a fresh local directory with two threads, 120 seconds per module and warnings as errors. All 100 audited theorems use only propext, Classical.choice and Quot.sound. See the [replay log](rebuild.log), [statement checks](examples.txt) and [axiom report](axioms.txt).

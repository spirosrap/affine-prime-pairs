> **Partial review · uniform estimates and conclusion unfinished.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# Paired rough sums — stopping record

This records work actually checked. The full proof audit is unfinished. [extension.md](paired-UNVERIFIED.md) is an unverified draft, including its proposed test and any assertion of a consequence. No use of the proposed .55 cutoff is certified.


## 1. Scope checked

With notation of paired.md lines 7–43 the bracket weights actual rough monic solutions of BZ−AC=ε by q^(−n). For deg C>U the unrestricted ordered sum is μ*μ*1 and either single short restriction vanishes by μ*1. Inclusion-exclusion gives μ=M+L even with repeated primes. The identity for the actual paired scalar is LL=μμ−Mμ−μM+MM with each symbol denoting the corresponding bracket, using deg Z>V too. MM needs its own estimate.

For the fixed cross term of lines 76–112, (H,Q)=1 is necessary. The quotient gives Z₁ uniquely, with A₁C₁ congruent to −ε/H mod Q. Repeats inside Q or H are allowed. With t=deg Q the normalized count is q^t times the hit probability. For y≥t it is exactly p_x(Q), from uniform C₁ residues. For y<t orthogonality selects frequencies N of degree below t−y, with monic phase e(NT^y/Q) and inverse phase e(−Nλ/A₁Q) interpreted using the inverse mod Q. Averaging B₁ and extracting q^(x+y−t) leaves q^(−d−e−f−g−i−j). The progression exponent calculation and original example margins can be regenerated with verify_paired.py. No error found in these checks. No completed certification of all uniform estimates or the implication to (43).

The F₃ grid reproduced 4,596 cases including 1,206 repeated moduli, 1,911 omitted-phase failures and 828 density differences. At Q=T², x=y=1, λ=2 the correct value is 2 versus 0 omitting the phase. At Q=T(T+1), x=1,y=2,λ=1 the count is 1, bracket 1/3 versus κ=4/9. Both signs and all eight signed blocks, 28 prefix tests, and additional edge cases are logged. These finite tests establish no decay. The remaining weighted signed long-long sum in (43) is open. No global cancellation or full prime-pair asymptotic follows.

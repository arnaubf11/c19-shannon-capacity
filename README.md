# A Lean-verified lower bound for the Shannon capacity of the 19-cycle

Arnau Bacardit Flotats, University College London (UCL), 16 December 2026

This directory is the complete verification material for the nine-page manuscript.
The source archive and the referee archive contain the same files under anc/.
To build the paper, run pdfLaTeX twice on main.tex in the parent directory.
For the checks below, work in the directory that contains this README.

## Check the version first

Compare the SHA-256 of SHA256SUMS with the digest printed in Section 7.3.
The manifest covers all other files in this directory, including subdirectories.
Preserve the supplied bytes and LF line endings.

    sha256sum SHA256SUMS
    sha256sum -c SHA256SUMS

On macOS, the corresponding commands are shasum -a 256 SHA256SUMS and
shasum -a 256 -c SHA256SUMS. The outer referee archive has a second manifest
for the paper, its source and all verification files.

## Reproduce the mathematics with Python

Use Python 3.9 or later. Only the standard library is required.

    python3 verify.py
    python3 verify.py --link
    python3 check_tables.py ../main.tex

The first command runs offline even when verify.py is the only file available.
It reconstructs the paths and edits, computes the deletion multiplicities of
Proposition 3, checks all five unions using translated binary boxes, tests
the substitution lists by position and evaluates both schedules by integer
arithmetic. It also checks both control rates, the uniform prefix interval
and the endpoints of Corollary 5. No search or random seed is required.

The second command includes the first. It also reassembles the two large
Lean lists in batch order, compares all six sets with the Lean data, checks
the three decimal files against Lean, and checks Ahmed's full integer against
the printed prefix, residue and rate interval. The third command checks the
TeX tables, the listed constants and the Lean rules and plans for transcription
errors. This last script expects the formatting of this version.

For a word x of length four, the set x + {0,1}^4 is taken modulo 19.
Two such sets intersect exactly if the words are confusable. Each union
must therefore occupy 16 times 7666 distinct points. This check of the seed
uses a different criterion from the formal checksum and neighbourhood proof.

## Rebuild the Lean formalization

Install Git and [Elan](https://github.com/leanprover/elan). The first run needs
network access for Lean 4.28.0 and the pinned dependencies, including Mathlib
v4.28.0. The optional thread limit reduces peak memory use.

    export LEAN_NUM_THREADS=2
    lake exe cache get
    lake build
    lake env lean -s65536 Comparison.lean

The default target builds C19.lean and Theorem 1 without importing Comparison.lean.
The last command checks Corollary 5 and the specialization to the earlier integer.
Use lake env lean -s65536 C19.lean to repeat the main statement and axiom queries.
The recorded replay is in verification.txt. The main theorem and corollary
depend only on propext, Classical.choice and Quot.sound. No external checker,
native decision procedure or solver is used by the Lean proof.

| Declaration in namespace C19 | Conclusion |
|---|---|
| base, base_weights, start_valid | Explicit family, weights, and existence of the starting profile |
| four_optimal, eight_letter | M4 equals 7666 and M8 is at least 58767565 |
| compact_independence, refined_independence | Independence bounds at lengths 14580 and 14372 |
| refined_interval30, rate_le_capacity | A strict root enclosure and its connection to capacity |
| stronger_decimal_bound | Theorem 1, with no hypotheses on an earlier construction |
| prefix_powers, prefix_interval30 | The printed 30 digits suffice to enclose the earlier rate |
| gap_of_prefix | Corollary 5, uniform in the 14343 omitted digits |
| ahmed_prefix, ahmed_residue | Exact prefix bounds and residue of the earlier integer |
| rate_gap, beats_ahmed | Gap for that integer and the resulting strict capacity comparison |

The last four rows are in Comparison.lean. The upper endpoints for roots
are bounds on the rates of individual codes. Optimality of the new rate and
historical priority are outside the formal claims.

## Decimal files and the comparison

Each file is a single unsigned decimal integer, with no separators, followed by
exactly one LF byte. Residues are taken modulo 1000000007.

| File | Code | Length | Digits | Residue |
|---|---|---:|---:|---:|
| m.txt | Refined | 14372 | 13958 | 847568781 |
| m_0.txt | Compact | 14580 | 14160 | 441524460 |
| m_A.txt | Ahmed | 14800 | 14373 | 188958459 |

For an optional direct comparison using a C compiler and the GMP library, run

    cc -O2 cross_power.c -lgmp -o cross_power
    ./cross_power

This program reads m.txt and m_A.txt and tests m^3700 > m_A^3593 directly.
It checks only the sign. The interval proof in the manuscript also quantifies the gap.

[Mustafa Ahmed, Explicit zero-error codes for odd cycles](https://doi.org/10.5281/zenodo.24837472)
reports the earlier cardinality as Cycle19.cardinal in
[Record.lean at the pinned commit](https://github.com/mustafa-sec/shannon-capacity-odd-cycles/blob/1fe5dbb8e086229fd2dbcbf383cf03e8f468fb68/lean/c19/Record.lean).
The file hash in Section 5.2 applies to all bytes of Record.lean. The separate
hash of m_A.txt in SHA256SUMS applies to the digits plus one line feed.

    python3 check_source.py

The optional command fetches the pinned source and checks its SHA-256,
the dimensions in the statement of Cycle19.record, and all 14373 digits
against both the text file and Comparison.lean. For an offline check, pass
the unmodified source file as the sole argument. The program reads that file
as text. We did not replay Ahmed's independence proof. The numerical comparison
and the new capacity bound require no assumption about the validity of his code.

## Proof map and attribution

- C19/Foundation.lean defines the strong power, capacity and substitution maps.
- Geometry, Data, Check, Small, Edges and Base certify the starting family.
  Upper proves optimality at length four by counting adjacent-symbol slices.
- Rules, Profiles and Plan verify the substitutions, transport realizability and
  specify the two trees. The unused seventh label O is empty in this construction.
  In the control calculation, deleting BPZ's weight-two label O has no effect
  because none of the three selected rules reads it.
- Compact, Refined and Bounds establish the counts and initial rate intervals.
  C19.lean gives the full main theorem and Comparison.lean the separate gap proof.

The definitions, product lemmas and rule tables in C19/Foundation.lean and
C19/Rules.lean adapt the work of Pjotr Buys, Sven Polak and Jeroen Zuiddam in
[shannon-capacity-lean](https://github.com/spectra-research/shannon-capacity-lean/tree/aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65).
The original copyright notices and Apache 2.0 license are included. The
adaptation retains the results needed here, targets Lean 4.28.0 and verifies
the selected tables by kernel reduction. The manuscript discloses the use of
generative AI in the research, formalization and writing.

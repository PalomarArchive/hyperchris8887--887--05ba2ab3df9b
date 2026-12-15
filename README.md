# Erdős problem 887 · Five divisors near the square root

Christopher Bowes · [Paper (PDF)](erdos887.pdf) · [Lean proof](Erdos887.lean) · [Complete project](erdos887-lean.zip) · [Independent rebuild](https://erdosproblemaday.com/day/887-five-divisors-near-sqrt-n-lean-rebuilt)

For every fixed C > 0 and all sufficiently large n, at most **five** divisors of n lie strictly between √n and √n + C n^(1/4). For every C > 2√3 infinitely many nonsquares attain five. The threshold may depend on C.

## Reproduce the December 2026 proof

Use Python 3, Git and Elan with the pinned Lean 4.34.1 toolchain. From the repository root run

```sh
python fetch.py
lake exe cache get
lake build Erdos887
lake env lean Bridge887.lean
```

The first command streams the [OpenAI archive](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) and extracts only the 1,266 checked imports. An existing GitHub source tarball can be passed as the first argument. The geometry build is substantial. Keep the committed Mathlib revision and manifest.

| File | Role |
| --- | --- |
| erdos887.pdf | Seven-page manuscript with both proof downloads linked to GitHub. All pages render identically to the original. |
| Erdos887.lean | Byte-for-byte proof checked by Erdős Problem a Day. The final declarations include Erdos887Verification.optimal and Erdos887Verification.attained. |
| Bridge887.lean | New bridge to [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9ffa7bd5a460631db90ce965bf3121f3d66d31fb/FormalConjectures/ErdosProblems/887.lean). Erdos887.sharp proves leastness in the floor/ceiling formulation. Parts i and ii follow with answer 5. |
| OAI.sha256 | Per-file digests from the independent rebuild. |

The [original PDF](https://github.com/hyperchris8887/887/blob/02738f6227620d734d951683897cf45ae5d69c21/erdos887.pdf) and [original checksums](https://github.com/hyperchris8887/887/blob/02738f6227620d734d951683897cf45ae5d69c21/SOURCE_SHA256.txt) remain pinned for independent comparison. Only two hyperlink targets changed in the reading copy. [Current checksums](SOURCE_SHA256.txt) cover the GitHub edition, the proof and the project ZIP. The SHA-256 of Erdos887.lean is `413f45dccfbb105a3bc209000da9b49f55304acbcf75561f5f935999c19e8b78`. Compare the [reviewers’ hashes, logs and original bridge](https://github.com/pw/erdosproblemaday-verification/tree/5d9136b402cec77607ebaf99517812624f4d1447/887/bowes-five-divisors-lean-rebuilt). Their report covers their own bridge. This repository gives both declarations their Formal Conjectures names and makes the least-bound claim explicit. Check the printed axiom reports for only propext, Classical.choice and Quot.sound or a subset.

## Provenance

The upper bound uses the proof of strong Bombieri–Lang from OpenAI’s Lean development. The original submission reports GPT-6.2 assistance. Codex prepared this package and its new bridge. The independent automated rebuild is separate from journal peer review and Palomar registration.

The code is licensed under Apache-2.0. The paper is © 2026 Christopher Bowes and is distributed separately from the code licence. Erdos887.lean identifies adaptations from OpenAI’s Apache-2.0 code. The statement text in Bridge887.lean is adapted from the Formal Conjectures Authors (2025, Apache-2.0). The Lake configuration, manifest and import checksums reproduce the reviewers’ dependency data.

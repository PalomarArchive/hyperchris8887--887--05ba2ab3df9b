# Erdős problem 887

Christopher Bowes · [Paper](erdos887.pdf) · [Lean project (ZIP)](erdos887-lean.zip) · [Independent rebuild](https://erdosproblemaday.com/day/887-five-divisors-near-sqrt-n-lean-rebuilt)

For every $C > 0$ and all sufficiently large $n$, at most **five** divisors of $n$ lie in
$(\sqrt n,\, \sqrt n + C n^{1/4})$. For every $C > 2\sqrt 3$, infinitely many nonsquares attain five.

[Erdos887.lean](Erdos887.lean) proves the sharp bound using [strong Bombieri–Lang](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean).
[Bridge887.lean](Bridge887.lean) derives [both Formal Conjectures statements](https://github.com/google-deepmind/formal-conjectures/blob/9ffa7bd5a460631db90ce965bf3121f3d66d31fb/FormalConjectures/ErdosProblems/887.lean) from that proof.

## Build

Requires Python 3, Git and Elan (Lean 4.34.1).

```sh
python fetch.py
lake exe cache get
lake build Erdos887
lake env lean Bridge887.lean
```

[Code licence](LICENSE) · [Checksums](SOURCE_SHA256.txt) · [Original submission](https://github.com/hyperchris8887/887/tree/02738f6227620d734d951683897cf45ae5d69c21)

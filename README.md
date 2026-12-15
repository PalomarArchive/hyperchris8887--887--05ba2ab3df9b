# Erdős problem 887

Christopher Bowes · [Paper](https://github.com/hyperchris8887/887/blob/58934d30250c15b967a612533ddc8d22e56857bd/erdos887.pdf) · [Original proof](https://github.com/hyperchris8887/887/tree/e5140fe1fecf4ae9a4574509bfa55745c9eed89f)

For every $C > 0$ and all sufficiently large $n$, at most **five** divisors of $n$ lie in
$(\sqrt n,\, \sqrt n + C n^{1/4})$. Five is optimal.

[Challenge](Challenge.lean) · [Solution](Solution.lean) · [Proof](Erdos887.lean) · [Sources](formalization.yaml)

```sh
lake exe cache get
lake build Challenge Solution
```

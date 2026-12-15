# Connectivity in the random-cluster model through nine vertices

**Partial result for [physics problem 15](https://lefttosolve.com/physics/p/random-cluster-connectivity-positive-correlation).** For every finite graph on at most nine vertices, every choice of positive edge activities and every $0<q<1$, two pairwise connectivity indicators have nonnegative covariance. This includes repeated terminals. The [composition argument](chains.md) extends the result to the two end tests of chains with arbitrarily many pieces of at most nine vertices each. Pieces with just three distinct boundary marks can have arbitrary size under the [overlap conditions](overlap.md). The argument leaves the unrestricted problem unresolved.

[Çiçeksiz and Ravichandran, Conjecture 6.3](https://arxiv.org/abs/2610.00549) state the general question. Earlier approaches include [Magicalliuning’s two-colour rank analysis](https://gist.github.com/Magicalliuning/7494d43594cbc0c518ac2e8901c49529) and [notes on gluing](https://gist.github.com/Magicalliuning/c77dc85412d5c822276663fd6b92236f). We make no claim of priority. This is a computer-assisted argument for review. It has not been formalized in Lean or accepted by Left to Solve.

## Statement and evidence

An edge set $S$ in a graph with vertex set $V$ has probability proportional to
$$
q^{k(S)}\prod_{e\in S} z_e,
$$
where $k(S)$ counts components including isolated vertices. Let $X$ and $Y$ indicate connections of the two specified pairs in this random subgraph. We seek $\mathbb E[XY]\ge\mathbb E[X]\mathbb E[Y]$.

* For four distinct marked vertices the [finite calculation](finite.md) proves two inequalities stronger than this covariance sign. It covers the whole parameter range by checking integer polynomial coefficients after a change of variables. No floating-point samples enter the proof.
* For three distinct marks the [comparison proof](overlap.md) uses the adjacent-edge and unwired-target lemmas in [Self-dual random-cluster interfaces below one](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/Self-dual-random-cluster-interfaces-below-one-September-23-2026/build/sections/01-pressure.tex). The finite calculation separately handles the three-mark coefficients that arise when contracting at least one edge. An identical pair of tests has nonnegative variance, and a loop gives a constant test.
* The [chain proof](chains.md) propagates the two stronger inequalities by exact algebra. It specifies the joining rule and the permitted end pairs. A direct rational check of 240 examples supplements the argument.

## Reproduce the checks

Use a POSIX shell, Python 3.10 or later and a C++17 compiler with threading support. Keep assertions enabled. From the repository root run

```sh
cd partial/connectivity
./replay.sh 8
```

The optional argument sets the worker count. Set `CXX` to select the compiler executable. The script creates a temporary directory here, regenerates the nine-vertex census, checks coverage and the inequalities, runs the shared-mark calculation, and checks the composition identities and sign example. It removes the temporary files on exit. Compare standard output with [audit.txt](audit.txt). Progress messages go to standard error. The main scan should report 508,140 graphs, 67,087,049,781 background colourings counted with multiplicity, and zero failures for each bound. These counts precede the recursive extension by the six possible terminal edges.

The supplied `graphs3.txt` through `graphs8.txt` contain edge lists generated locally by [graphs.py](graphs.py). The replay independently verifies their coverage. Optional regeneration in a separate directory uses [pynauty](https://pypi.org/project/pynauty/2.8.8.1/) 2.8.8.1. The replay itself needs only the Python standard library.

## Why the change of variables matters

The unshifted covariance polynomial can have a negative coefficient. For the twelve-edge graph and probes in [witness.py](witness.py), let $x=1/q$. The coefficient of the product of all edge activities, each to the first power, in the unnormalized covariance after removing $q^{2|V|}$ is
$$
x^7(1+10x+31x^2+22x^3-20x^4+16x^5).
$$
A direct count of the 4,096 colourings gives 440 positive and 480 negative terms at rank sum 11, with a factor of one half from exchanging the colours. This rules out a separate sign argument at every rank sum. The coefficients after substituting $x=1+y$ are all nonnegative.

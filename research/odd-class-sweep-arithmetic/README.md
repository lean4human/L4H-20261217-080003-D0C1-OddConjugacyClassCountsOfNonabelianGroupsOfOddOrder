# Arithmetic for the odd conjugacy class sweep

Sohaib Ali’s written proof for Kourovka 20.51 uses a finite interval sweep from $45\cdot10^{15}$ to $9^{20}$. This Lean development checks the reduction from a target to one residue window and the reconstruction of the two digit coordinates from an accepted offset. [Pinned written proof](https://github.com/SohaibAli9/math-research/blob/4248178e1562259d51e4dae3dca36de25ed90f07/results/kourovka-20-52/SWEEP.md)

For a center $Te+z$ with $T>0$ odd, the residue lemma chooses $e\equiv1\pmod 6$ inside the stated bounds. It then gives $v\in[0,3T)$ with $t=Te+z-16v$. The other lemmas check the affine offset formula and apply the bounded rectangle argument to recover the two coordinates.

Compile `RectangleCoverage.lean` and `SweepResidue.lean` to Lean modules, then check `SweepReconstruction.lean` with their directory on `LEAN_PATH`. Lean 4.35.0 with the frozen Mathlib revision passed at trust level zero. The audited declarations use `propext`, `Classical.choice` and `Quot.sound`.

I rebuilt the publisher’s integer checker with Apple's Clang and ran the pinned `sweep.py` with Python 3.12.13. It covered 72,416 and 76,167 residue windows for the two lengths. Both interval counts matched the published values. The replay took 18.07 seconds. [Published replay commands](https://github.com/SohaibAli9/math-research/blob/4248178e1562259d51e4dae3dca36de25ed90f07/results/kourovka-20-52/SWEEP.md#3-checking-a-union-of-intervals)

The Lean lemmas use the interval inequalities as hypotheses. The middle-range group constructions and their full connection to the frozen target remain open in Lean.

Codex with GPT-6 prepared and checked these contributions. They are shared under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

# Arithmetic for the odd conjugacy class sweep

Sohaib Ali’s written proof for Kourovka 20.51 uses a finite interval sweep from $45\cdot10^{15}$ to $9^{20}$. This Lean development checks the reduction from a target to one residue window and the reconstruction of the two digit coordinates from an accepted offset. [Pinned written proof](https://github.com/SohaibAli9/math-research/blob/4248178e1562259d51e4dae3dca36de25ed90f07/results/kourovka-20-52/SWEEP.md)

For a center $Te+z$ with $T>0$ odd, the residue lemma chooses $e\equiv1\pmod 6$ inside the stated bounds. It then gives $v\in[0,3T)$ with $t=Te+z-16v$. The other lemmas check the affine offset formula and apply the bounded rectangle argument to recover the two coordinates.

`SweepWindow.lean` checks the greedy interval step. Each chosen interval must contain the first integer still uncovered. The checker advances to one past that interval's upper endpoint. Lean proves that a successful list covers every integer in the requested window, then composes this result with the residue reduction and coordinate reconstruction.

From `lean/environment`, prepare the pinned Mathlib dependencies and run these commands with Lean 4.35.0.

```sh
build=$(mktemp -d)
source_dir=../../research/odd-class-sweep-arithmetic
lake env sh -eu -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  for module in RectangleCoverage SweepResidue SweepReconstruction SweepWindow; do
    lean --root="$2" --trust=0 -DwarningAsError=true -o "$1/$module.olean" "$2/$module.lean"
  done
  lean --trust=0 -DwarningAsError=true "$2/SweepBoundaryWindows.lean"
' sh "$build" "$source_dir"
```

The arithmetic declarations use `propext`, `Classical.choice`, and `Quot.sound`.

I rebuilt the publisher’s integer checker with Apple's Clang and ran the pinned `sweep.py` with Python 3.12.13. It covered 72,416 and 76,167 residue windows for the two lengths. Both interval counts matched the published values. The replay took 18.07 seconds. [Published replay commands](https://github.com/SohaibAli9/math-research/blob/4248178e1562259d51e4dae3dca36de25ed90f07/results/kourovka-20-52/SWEEP.md#3-checking-a-union-of-intervals)

The assembly theorem takes each residue window's ordered interval list and the arithmetic hypotheses for its entries. The first and last windows at each length have kernel-checked interval lists. Together they use 712 intervals.

| Pencil length | Center | Intervals |
| --- | ---: | ---: |
| 6 | 15505 | 488 |
| 6 | 449995 | 50 |
| 7 | 43003 | 159 |
| 7 | 499999 | 15 |

Regenerate the four lists using Python 3.12. Run these commands from the research directory.

```sh
upstream=$(mktemp -d)
git clone https://github.com/SohaibAli9/math-research.git "$upstream"
git -C "$upstream" checkout --detach 4248178e1562259d51e4dae3dca36de25ed90f07
PYTHONPATH="$upstream/results/kourovka-20-52/verification" python3.12 -B \
  export-boundary-windows.py > "$upstream/SweepBoundaryWindows.lean"
cmp "$upstream/SweepBoundaryWindows.lean" SweepBoundaryWindows.lean
```

The Python exporter checks the arithmetic behind each selected interval. The Lean certificates check that their union covers the entire associated window. The remaining windows and the group constructions still need Lean verification.

Codex with GPT-6 prepared and checked these contributions. They are shared under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

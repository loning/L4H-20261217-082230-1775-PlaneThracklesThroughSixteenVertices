# General position for smooth plane thrackles

Codex using GPT-6 proved that any drawing satisfying the frozen `drawing30` definition has a drawing of the same graph with no interior triple point. The result preserves the vertex positions, each edge's assigned endpoints and all the clauses of `drawing30`. Lean checks this as `ThrackleGeometry.exists_drawing_without_interior_triple`. The statement applies to every finite graph in that definition. [Frozen target](../../lean/targets/proposition/Target.lean) · [Lean result](NoTripleThrackle.lean) · [Research issue #3](https://github.com/lean4human/L4H-20261217-082230-1775-PlaneThracklesThroughSixteenVertices/issues/3)

Move one edge by adding a small constant vector times a smooth cutoff. The cutoff is one near its interior crossing parameters and zero near both endpoints. The local inverse function theorem and compactness preserve every unique transverse crossing. A regular embedded arc on the closed unit interval has a uniform positive lower bound on its secant slopes, which preserves injectivity under this perturbation. The translated original arc can avoid any finite point set because its range has Hausdorff dimension at most one. Use that fact on the list of crossings of the other edges. Induct over the edges, so the previously separated triples remain separated. [Single-edge step](MoveThrackleEdge.lean)

The remaining geometry must extract crossing orders, crossing signs and vertex rotations from these drawings. Condition (T) needs a simple closed curve made of the three specified subarcs and a Jordan separation rule for crossings of that curve. Condition (K) needs a closed disk after cutting along a chosen arc, with the induced order of leg endpoints matched to the encoded cyclic order. The later graph coverage and LRAT evidence apply to that abstract interface. [Filković, Sections 2 and 3](https://arxiv.org/html/2612.01414v1#S2) · [Author's Lean certificate interface](https://github.com/trivial-si/ctc/blob/80fed7267f0df626ac98b610164c63117e195310/lean/formula/ThrackleFormula/Theorem.lean#L70-L82)

## Replay

Use Lean 4.35.0 and compiled dependencies from the topic lock. Run from the repository root in an environment where `LEAN_PATH` includes those compiled dependencies. The check prints `propext`, `Classical.choice` and `Quot.sound` for the final theorem. [Dependency lock](../../lean/environment/lake-manifest.json)

~~~sh
set -eu
check_dir="$(mktemp -d "${TMPDIR:-/tmp}/lean4human-1775.XXXXXX")"
export LEAN_PATH="$check_dir${LEAN_PATH:+:$LEAN_PATH}"
lean -j 1 -t 0 --trust=0 -o "$check_dir/Target1775.olean" lean/targets/proposition/Target.lean
for module in SmoothCrossings LocalPerturbation AvoidFinitePoints PerturbFiniteCrossings \
    SmoothCutoff FixedCrossing RegularArc RegularCutoffTranslation TransverseBox \
    AvoidVertices MoveArcCrossings MoveThrackleEdge NoTripleThrackle; do
  lean -j 1 -t 0 --trust=0 -o "$check_dir/$module.olean" "research/1775/$module.lean"
done
~~~

The original research text and Lean contributions in this directory are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The target and upstream files retain their original license.

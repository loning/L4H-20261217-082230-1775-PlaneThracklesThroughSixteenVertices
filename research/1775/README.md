# General position and condition (T) for smooth plane thrackles

This research note verifies the missing geometric step behind the frozen 16-vertex thrackle target. Starting from the exact drawing30 definition, Lean proves an equivalent drawing with no interior triple point. A smooth cutoff translation of one edge preserves endpoints, regularity, injectivity, all unique transverse pair crossings, and vertex avoidance. A finite induction separates all interior triple intersections. The final theorem is ThrackleGeometry.exists_drawing_pattern_satisfying_T.

The proof then extracts the paper's abstract pattern. It defines crossing signs from ordered tangent determinants, crossing orders from the first edge parameter, and vertex rotations from outgoing tangent angles. The tangent angle is injective at each vertex because incident tangents are pairwise nonparallel. The triangle formed by two adjacent edges and a third independent edge is an embedded circle. The pinned Schoenflies development proves that its image is a Jordan curve and separates the plane. Compact local charts show each transverse crossing switches the inside colour. A finite parity lemma turns the number of crossed sides into the F2 equation in condition (T). The exact Pattern, T, sideCounts and Colouring definitions come from the author's pinned MIT-licensed source at commit 05a43d29cde026618777db3d4e4316204ccca237.

The remaining bridge is condition (K). It requires a second formalization of the sphere cut along one edge, the cyclic order of leg endpoints, and the two-leg chord intersection parity. The original target remains unproved until this K bridge and the finite certificate coverage are connected.

## Reproduction

Use the target lock's Lean 4.35.0 and Mathlib revision. Set LEAN_PATH to include the topic's compiled dependency objects and the pinned Schoenflies source objects. Each module below passed with trust zero and reports only propext, Classical.choice and Quot.sound.

~~~sh
set -eu
check_dir="$(mktemp -d "${TMPDIR:-/tmp}/lean4human-1775-t.XXXXXX")"
export LEAN_PATH="$check_dir${LEAN_PATH:+:$LEAN_PATH}"
lean -j 1 -t 0 --trust=0 -o "$check_dir/Target1775.olean" lean/targets/proposition/Target.lean
for module in ThrackleGeometry PatternData DrawingPattern VertexAngles VertexRotation TriangleLoop ThrackleTriangle TriangleUnitLoop TriangleJordan TriangleSeparation JordanLocalRegions CrossingAxisChart CrossingSwitch CrossingSide TriangleColourParity TriangleSides TriangleSideParity TriangleCorners TriangleClear TriangleParity DrawingColouring DrawingSideCounts DrawingConditionT DrawingExistsT; do
  lean -j 1 -t 0 --trust=0 -o "$check_dir/$module.olean" "research/1775/$module.lean"
done
~~~

The repository source and this note are available under CC BY 4.0. The frozen target and upstream sources retain their original licenses.

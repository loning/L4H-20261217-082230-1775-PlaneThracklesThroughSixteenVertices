# Crossing patterns of smooth plane thrackles

The frozen `drawing30` definition permits interior triple points. Lean proves that any such drawing has a drawing of the same graph, with the same vertex positions, that has no interior triple point. The new drawing yields a pattern that satisfies conditions (T), (K1) and (K2) in Ivan Filković's Lean SAT encoding. [Drawing-to-pattern theorem](DrawingSatisfies.lean) [Frozen target](../../lean/targets/proposition/Target.lean) · [Filković §2](https://arxiv.org/html/2612.01414v1#S2)

A smooth cutoff translation preserves the endpoints, regularity, injectivity and unique transverse pair crossings of a moved edge. A finite induction then removes all interior triple points. The proof reads crossing orders from the parameters and vertex rotations from the outgoing tangent angles. It assembles each triangle from three subarcs and applies the Jordan curve theorem to its image. A transverse crossing switches the inside colour, and the parity of the crossed sides gives the equation in (T). [General position](NoTripleThrackle.lean) · [Condition (T)](DrawingConditionT.lean)

For condition (K), Lean constructs a common closed rectangular neighborhood in normal coordinates along any edge. Each independent edge meets it in one closed subarc that crosses from one long side to the other. The sides agree with the crossing sign in the extracted pattern. Each adjacent edge meets the neighborhood in one initial subarc when parametrized away from the shared vertex. Its unique exit is on a long side selected by the outgoing tangent. The first coordinates of the independent edges’ exits agree with the order in the author’s crossing pattern. At a cut endpoint, the normal chart preserves the counterclockwise angle separation. Lean matches the recorded rotation rank to that angle. Lean proves that the clockwise boundary comparison at each cut endpoint agrees exactly with the reverse rank in the author’s rotated list. This covers exits on either the same or opposite long sides of a single neighborhood. Each remaining leg is parametrized from its attached vertex to the exit. Its normal coordinate has a nonzero derivative there. The exit points follow the same clockwise order as the author's `precedes` on one rectangle. The cut can avoid every other vertex and independent crossing off the cut edge. On the same cut, the author's `meetsLeg` predicate detects exactly which exterior leg contains each such crossing. Two legs attached to one vertex form a simple arc with its endpoints on the cut boundary. Lean also identifies each `k2term` with the determinant sign of the oriented legs when they cross, and zero otherwise. The clockwise boundary walk gives the two boundary arcs between any pair of distinct exits. A third exit lies on the open forward arc exactly when the author's `inside` predicate holds. Closing a crosscut with the forward boundary arc gives a Jordan curve. Lean matches the author's `inside` value at each other leg exit to the Jordan region approached from outside the cut. The local Jordan-side lemmas now show that a transverse crossing changes the region indicator with the sign of the directed determinant. A finite interval sum telescopes to the endpoint indicators. The three-edge rotation test in (K1) gives the exact angular sector of the middle leg at its vertex. Straightening the two outer legs gives a local Jordan chart, and the third leg stays in a single region along its open interval. The cut can be chosen with positive Jacobian across its entire closed rectangle. At the first exit, the forward boundary tangent lies to the right of the outgoing crosscut tangent, and the continuation of the leg enters the interior of the cut. Small forward displacements lie on the actual chosen boundary arc. The region assignment extends along the first exterior leg and agrees with the counterclockwise sector at the common vertex. A third leg in this sector reaches the selected forward boundary arc. The extracted pattern therefore satisfies the author's exact condition (K1) for every cut edge. The chosen region follows the right side of both pieces of the directed crosscut. For each leg of a second crosscut, its signed intersections sum to the difference between the indicators at its attached vertex and its exit. The two vertex contributions cancel when the first leg is reversed. This proves the author's exact four-term identity (K2) for every cut edge. [Cut neighborhood](DrawingCut.lean) · [Order on the long sides](DrawingCutPatternOrder.lean) · [Endpoint rotation and exit order](DrawingCornerBoundary.lean) · [Full boundary order](DrawingBoundaryOrder.lean) · [Open boundary arcs](DrawingCutInside.lean) · [Orientation at an exit](CutExitOrientation.lean) · [Condition (K1)](DrawingConditionK1.lean) · [Condition (K2)](DrawingConditionK2.lean) · [Filković §2.3](https://arxiv.org/html/2612.01414v1#S2.SS3)

Lean rules out a four-cycle in a smooth thrackle. At a cut along one of its edges, K2 gives a single nonzero term for the opposite-edge crossing. Its two exit indicators are equal. [Four-cycle exclusion](NoFourCycle.lean)

The 16-vertex target also requires connecting the finite graph coverage and the finite certificate results to the frozen drawing. [Certificate interface](https://github.com/trivial-si/ctc/blob/80fed7267f0df626ac98b610164c63117e195310/lean/formula/ThrackleFormula/Theorem.lean#L70-L82)

## Replay

Use Lean 4.35.0 and set `LEAN_PATH` to include the topic's compiled dependencies. For `ctc_src` use the root of Filković's repository at commit `80fed7267f0df626ac98b610164c63117e195310`. For `schoenflies_src` use the root of Álvaro Begué's repository at commit `05a43d29cde026618777db3d4e4316204ccca237`. The script copies both source sets to its own build directory. It adapts one proof in Begué's `Subarc.lean` for the topic's newer Mathlib. [Topic lock](../../lean/environment/lake-manifest.json) · [Filković source](https://github.com/trivial-si/ctc/tree/80fed7267f0df626ac98b610164c63117e195310/lean/formula/ThrackleFormula) · [Begué source](https://github.com/alonamaloh/schoenflies-lean/tree/05a43d29cde026618777db3d4e4316204ccca237)

Run from the topic checkout. The checkpoints report `propext`, `Classical.choice` and `Quot.sound`.

~~~sh
set -eu
check_dir="$(mktemp -d "${TMPDIR:-/tmp}/lean4human-1775-t.XXXXXX")"
mkdir -p "$check_dir/ctc/ThrackleFormula" "$check_dir/jordan" "$check_dir/proof"
for module in Expr IntExpr Graphs Conditions Spec Edges; do
  file="ThrackleFormula/$module.lean"
  install -m 644 "$ctc_src/lean/formula/$file" "$check_dir/ctc/$file"
done
while IFS= read -r module; do
  mkdir -p "$check_dir/jordan/${module%/*}"
  install -m 644 "$schoenflies_src/$module.lean" "$check_dir/jordan/$module.lean"
done <research/1775/jordan-modules.txt
git -C "$check_dir/jordan" apply --unidiff-zero "$PWD/research/1775/schoenflies-compat.patch"
export LEAN_PATH="$check_dir/proof:$check_dir/ctc:$check_dir/jordan${LEAN_PATH:+:$LEAN_PATH}"
for module in Expr IntExpr Graphs Conditions Spec Edges; do
  (cd "$check_dir/ctc" && lean -j 1 -t 0 --trust=0 -o "ThrackleFormula/$module.olean" "ThrackleFormula/$module.lean")
done
while IFS= read -r module; do
  (cd "$check_dir/jordan" && lean -j 1 -t 0 --trust=0 -o "$module.olean" "$module.lean")
done <research/1775/jordan-modules.txt
lean -j 1 -t 0 --trust=0 -o "$check_dir/proof/Target1775.olean" lean/targets/proposition/Target.lean
for module in SmoothCrossings LocalPerturbation AvoidFinitePoints PerturbFiniteCrossings \
    SmoothCutoff FixedCrossing RegularArc RegularCutoffTranslation \
    TransverseBox AvoidVertices MoveArcCrossings MoveThrackleEdge \
    NoTripleThrackle ThrackleGeometry PatternData DrawingPattern \
    VertexAngles VertexRotation TriangleLoop ThrackleTriangle \
    TriangleUnitLoop TriangleJordan TriangleSeparation JordanLocalRegions \
    CrossingAxisChart CrossingSwitch CrossingSide TriangleColourParity \
    TriangleSides TriangleSideParity TriangleCorners TriangleClear \
    TriangleParity DrawingColouring DrawingSideCounts DrawingConditionT \
    DrawingExistsT CompactInjectiveThickening NormalCoordinates NormalCrossingSign \
    StrictDerivativeOrder NormalCrossingMonotone CutEdgeLocalization CutRectangle \
    StripParameters CutExitDerivativeNear NormalChartOrientation CrossingCutStrip DrawingCutCrossings OutwardArc \
    CutEndpointDisplacement CutEndpointStrip DrawingAdjacentCut DrawingCut \
    CutOrderTolerance DrawingCutCrossingOrder DrawingCutPatternOrder \
    CutAngleOrder CutNormalAngle CutCyclicAngle CutSortedRotation CutCornerOrder CutCornerAngle \
    DrawingVertexRotation DrawingCornerRank DrawingCornerCoordinates \
    CutEndpointSlopes CutSignedOrder CutCornerExitOrder DrawingCornerExit \
    DrawingCornerPair DrawingCornerNeighborhoods DrawingCornerOppositeSides \
    DrawingCutCornerOrder DrawingCCWFrom CutCornerBoundary DrawingCornerBoundary \
    CutPositionTolerance DrawingExitPlace CutBoundaryDistance DrawingLeg CutLegExit \
    CutAvoidCrossings ExteriorMeetsLeg DrawingLegExit DrawingLegPlace CutLegSide DrawingBoundaryOrder \
    ExteriorLegArc ExteriorLegMeet ExteriorLegSign ExteriorK2Term JoinExteriorLegs \
    CutRectangleFrontier CutBoundaryWalk CutWalkExits CutWalkFrontier CutWalkSurjective \
    ChartCutWalk LoopForwardArc CutForwardGerm DrawingCutInside \
    ExteriorCrosscutRegion CutInsideRegion LongSideExitRegion ExteriorRegionAtExit \
    DistinctLegExits CutExitOrientation ArcEndpointGerm ExteriorLegNormalChart \
    SignedCountInterval NormalChartHalfBoxes NormalSideLocallyConstant NormalSideConstant \
    NormalSideTransport CrossingNormalHalfBoxes CrossingRegionJump SignedRegionCount \
    JordanTwoRays TwoArcsAtVertex TwoRayDerivative DeterminantCCW CoordinateSector \
    TwoRayNormalSide TwoRayRegionSides TwoRayExitRegion TwoRayJointSides \
    ExteriorFirstLegSide ExteriorJointRegion \
    DrawingExteriorRegions OutgoingArcSector ThirdLegRegion AdjacentLegSector \
    RotatedTriple DrawingInOrder DrawingConditionK1 \
    OrientedRegionJump ExteriorLegCrossing ExteriorIntersectionJump TwoCrossingCount \
    ExteriorLegCount DrawingConditionK2 DrawingSatisfies NoFourCycle; do
  lean -j 1 -t 0 --trust=0 -o "$check_dir/proof/$module.olean" "research/1775/$module.lean"
done
~~~

The original research text and Lean contributions in this directory are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The frozen target and the two upstream projects retain their original licenses.

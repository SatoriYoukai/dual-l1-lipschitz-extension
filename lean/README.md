# Dual L¹ distortion and Lipschitz extension

This Lean development proves [Naor's Conjecture 60](https://arxiv.org/pdf/2112.11523v5#page=32) with absolute constant **16000**. The proof uses a compactly supported density on the source space. It requires no sparsification theorem, no assumption that a metric embedding is linear, and no assumption that either infimum is attained.

## Main statements

The theorems are in namespace `DualExt`. Let X be a real normed space of positive finite dimension n.

* [`dual_extension_bound`](Dual/Result.lean) proves **e(X) ≤ 16000 c_{L¹}(X*) √n**. The theorem `uniform_bound` states the existence of a single positive constant with this property for all such spaces.
* [`extend_from_dual_embedding`](Dual.lean) spells out the metric inequalities and the extension itself. For every metric embedding of the continuous dual with distortion D and positive scale, every subset A of X, every real Banach target Z and every 1-Lipschitz map from A into Z, it produces an extension of Lipschitz constant at most 16000 D √n. X and Z have independent universe parameters.
* [`Definitions`](Dual/Definitions.lean) uses the operator norm on the continuous dual and the real space L¹ of the unit interval with Lebesgue measure. Both constants are real infima over admissible bounds at least one. [`extensionCosts_iff`](Dual/Models.lean) verifies that ambient representatives give exactly the same extension predicate as maps from the subtype A. The theorems `distortion_nonempty` and `extensionCosts_nonempty` prove nonemptiness of the two sets.

## Rebuild and audit

The toolchain is Lean 4.33.1. The mathlib commit is `0df444a360eaa60ab8c11dca51a86af692955474`. The Lake manifest pins the remaining dependencies. Run the following commands in this directory with elan, Git and sha256sum available.

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build Dual
lake env lean Audit.lean
sha256sum -c SHA256SUMS
```

The cache step only fetches prebuilt dependencies and can be omitted. [Audit.lean](Audit.lean) prints the definitions, checks key theorem signatures and reports the axioms of the main results. The expected axiom set is `propext`, `Classical.choice`, `Quot.sound`. Preserve file bytes when verifying checksums.

## Proof guide

1. [Linearization](Dual/Linearization.lean) smooths a metric embedding with a probability bump. A uniform mesh on each segment bounds the average directional derivative from below. Finite products of meshes handle a finite net of directions at once. Simultaneous sign partitions in L¹ preserve the norms of the sampled derivative vectors under a linear contraction to a finite ℓ₁ space. Stacking the coordinates and extending the lower estimate from the net costs a factor of two.
2. [Coordinates](Dual/Coordinates.lean) uses separation in [Polar](Dual/Polar.lean) to obtain generators aᵢ with a contractive synthesis map from a cube. Each x has a lift of sup norm at most 2D ‖x‖. The number of generators can be arbitrarily large.
3. [Weights](Dual/Weights.lean) constructs positive weights by finite iteration. Their sum is at most 2n. [Transport](Dual/Transport.lean) introduces arctangent coordinates. The inverse derivative bounds in [MDirection](Dual/MDirection.lean) control a weighted trace and a prescribed direction.
4. [Cutoff](Dual/Cutoff.lean) uses the positive part of 1 − W/n to the power 2n on the open image, extended by zero elsewhere. Compact sublevel sets and the derivative of the potential permit integration by parts. The resulting [moment bounds](Dual/Budget.lean) and the [translation estimate](Dual/Translate.lean) give a [probability density](Dual/DirectBound.lean) supported in the ball of radius 2 with L¹ translation constant at most 8D √n.
5. [Selector](Dual/Selector.lean) constructs a strongly measurable near-point approximation for arbitrary nonempty subsets, including nonclosed subsets. [Convolution](Dual/Convolution.lean) averages it at each scale. [Glue](Dual/Glue.lean) interpolates between adjacent dyadic scales. [Core](Dual/Core.lean) includes the empty subset and turns a translation constant K into an extension constant 2000 K. [Result](Dual/Result.lean) combines these bounds and takes the infimum over the metric distortions.

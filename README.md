# Lipschitz extension and the L₁ distortion of the dual

Siyuan Li

The [paper](main.pdf) and [single-file LaTeX source](main.tex) give two proofs of [Naor's Conjecture 60](https://arxiv.org/pdf/2112.11523v5#page=32). If $X$ is a real $n$-dimensional normed space with $n\ge 1$, then

$$
\mathsf e(X)\le 1080\,c_{L_1}(X^*)\sqrt n.
$$

Here $\mathsf e(X)$ measures the loss in extending Lipschitz maps from arbitrary subsets of $X$ to all of $X$, with arbitrary real Banach targets. The distortion $c_{L_1}(X^*)$ allows nonlinear embeddings of the continuous dual into $L_1([0,1])$.

## Proofs

Section 2 converts bounds on the change of a probability measure under translation into an extension operator. The operator averages nearby prescribed values at two consecutive scales. For nonempty data its range is contained in the closed convex hull of the prescribed values.

Section 3 constructs a density on each full-dimensional symmetric zonotope. In arctangent coordinates a weighted trace inequality bounds all directional derivatives of the density in $L_1$. The resulting estimate depends on the ambient dimension alone. Section 4 gives a finite-dimensional linearization of the original metric hypothesis and deduces the theorem by duality.

Section 5 gives the same order bound with a different universal constant. It uses a product density on a cube and [Reis and Rothvoss, Theorem 1](https://arxiv.org/pdf/2606.28147v2#page=3), at accuracy $1/2$. The first proof is independent of that sparsification theorem.

## Formal scope

The [Lean 4 project](lean/README.md) verifies the conjecture with the universal coefficient **16000** by a variant of the direct proof. It uses a finite weight iteration, described at the end of the paper. The smaller coefficient **1080** and the independent proof in Section 5 are paper results.

- [`DualExt.extend_from_dual_embedding`](lean/Dual.lean) starts from a metric embedding at any admissible distortion and positive scale and gives an extension of a map on an arbitrary subset into an arbitrary real Banach space.
- [`DualExt.dual_extension_bound`](lean/Dual/Result.lean) states the inequality for the two infima. [`DualExt.uniform_bound`](lean/Dual/Result.lean) places the universal constant before the quantifier over source spaces.
- [`DualExt.extensionCosts_iff`](lean/Dual/Models.lean) relates the definition in [Definitions.lean](lean/Dual/Definitions.lean) to maps defined on a subset.

The formal proof is independent of the external sparsification theorem. The assertions about linearity of the extension operator and its range in the closed convex hull are proved on paper.

## Reproduction

Verify the distributed files before rebuilding. A new PDF may differ in metadata. Use pdfLaTeX with `geometry`, `amsmath`, `amssymb`, `amsthm`, `mathtools` and `hyperref`. The source uses `microtype` when available.

```sh
sha256sum -c SHA256SUMS
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

The formalization pins Lean 4.33.1 and the [Mathlib revision](lean/lakefile.toml). With elan, Git and access to the pinned dependencies, run

```sh
cd lean
sha256sum -c SHA256SUMS
lake exe cache get
lake build Dual
lake env lean Audit.lean
```

[Audit.lean](lean/Audit.lean) prints key statements and axiom dependencies. Only `propext`, `Classical.choice` and `Quot.sound` are expected.

## Disclosure

Siyuan Li set the research goals and acceptance criteria. OpenAI Codex with GPT models developed the proofs, drafted the manuscript, wrote the Lean code and performed internal AI reviews. No independent human peer review is claimed.

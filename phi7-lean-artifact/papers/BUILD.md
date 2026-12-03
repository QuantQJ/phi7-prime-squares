# Building the formalization report

From this directory run `tectonic lean-arithmetic-to-chart.tex`, or use a compatible LaTeX installation. The local preamble sets version 0.2.0. This report describes the conditional end-to-end endpoint in the parent repository's `lean-additions/`, not only the historical 63-module core.

To compile the proof source, use the repository-root `scripts/verify_release.py` with the pinned Lean and cached Mathlib environment described by the root README. Building the PDF does not verify the Lean proof.

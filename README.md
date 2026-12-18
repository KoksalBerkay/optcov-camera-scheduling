# The limits of OptCOV for camera scheduling

[Köksal Berkay Denktaş](https://orcid.org/0009-0008-9261-1007) · [Manuscript PDF](paper/Denktas%20-%20The%20limits%20of%20OptCOV%20for%20camera%20scheduling.pdf)

The paper studies the fixed-coverage, positive-probability, unit-energy stochastic request model of [Yu and Sharma (2009)](https://doi.org/10.1117/12.807958) and their [2010 journal treatment](https://doi.org/10.1109/TIP.2010.2046794). An exact three-camera counterexample shows suboptimality for both the box approximation and the true expected lifetime. The worst-case approximation ratio is zero, even with uniform requests and equal, arbitrarily large batteries. For a fixed network and growing batteries, a fractional max-flow allocation determines the leading optimum with a square-root error bound.

[Zenodo preprint · DOI 10.5281/zenodo.25377550](https://doi.org/10.5281/zenodo.25377550)

## Reproduce the checks

Run ./check.sh with Lean 4.36.0 and Python 3. The formalization imports Init and needs no Mathlib. Set LEAN=/path/to/lean to use an installed Lean 4.36.0 binary. To compile the manuscript, run pdflatex paper.tex twice in the paper directory.

| Claim | Verification |
| --- | --- |
| Finite horizon and optimality of the three-camera Bellman recursion | OptCOVCore.live_trail_le_stock, every_policy_le_bellman, best_policy_attains_bellman |
| Box tail sums, global and fallback scores | exact_box_prefixes, exact_box_zero_tail, exact_box_comparison, exact_local_scores, exact_global_scores |
| Strict suboptimality of OptCOV in the instance | optcov_selects_AB, exact_operational_postvalues, exact_ex_ante_values, optcov_strictly_suboptimal |
| General flow theorem, sharp order of the error, and worst-case ratio | Proofs in the manuscript |

[AXIOMS.txt](AXIOMS.txt) records the Lean axiom audit. The Python checker independently computes the finite example and verifies the capacity, integer-splitting and ratio identities for 378 instances of the adverse family.

## License and citation

[CC BY 4.0](LICENSE). See [CITATION.cff](CITATION.cff) for citation metadata.

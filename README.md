# Counterexamples and cube-root bounds for edge coloring with announced absences

**Peiwei Wu** · [ORCID 0009-0008-3096-1669](https://orcid.org/0009-0008-3096-1669)  
**Qian Peng (corresponding author)** · [Email](mailto:qianpeng@student.unimelb.edu.au) · [ORCID 0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485)

[Read the paper](paper/s_avoiding_edge_coloring.pdf) · [LaTeX source](paper/s_avoiding_edge_coloring.tex)

## Results

An edge must avoid the colors announced as unavailable by either endpoint. Write $\chi'_F(G)$ for the least palette size for an assignment $F$, and $\chi^s(G)$ for its maximum when each vertex forbids at most $s$ names.

- **Schauz's conjecture.** For every $s\ge1$, a family of subdivided complete bipartite graphs with a common hub has a prescribed assignment requiring exactly $\Delta+2s+1$ colors. This disproves the proposed value $\Delta+2s$. The example has $\chi'=\Delta+1$, so its prescribed cost is exactly $\chi'+2s$. [Schauz, Conjecture 2.1](https://arxiv.org/abs/1509.00488)
- **Upper bounds.** A count of legal transfers gives a square-root additive bound over $\chi'$ on every loopless multigraph, with sharper bounds under degree, density or local frequency assumptions. Ranked exchanges of alternating paths give $\chi^s\le\chi'+rs+2s-1$ on $r$-colorable multigraphs and $\chi^1\le\chi'+r$. A legal sequence starting at any conflict-erased seed achieves the stated palette budgets.
- **Cube-root bound.** Partitioning the vertices allows the two estimates to be used on disjoint edge sets. For fixed $s$ on a simple graph the resulting bound is $\Delta+O_s((\Delta\log(\Delta+2))^{1/3})$. The paper also gives the dependence on maximum edge multiplicity.
- **Transport on trees.** For every $m$ and every incoming cap $k\ge2$, there are optimal-seed trees with one or two absences on which any repair confined to $m$ old colors fails, even if the blanks may be reoriented. A sequence using $m+1$ distinct colors succeeds. Other trees require arbitrarily many kicks even when global Kempe switches are allowed.

The general singleton upper bound $\chi^1\le\chi'+5$ and one-color obstructions at incoming caps two and three are due to Peng and Wu. The universal inequalities $\chi^s\le\chi'+2s$, $\chi^s\le\chi'+O(s)$, $\chi^2\le\chi'+C$ for an absolute $C$, and $\chi^1\le\chi'+4$ remain open. [Peng and Wu, *One-color transport for edge and total coloring of multigraphs*](https://doi.org/10.5281/zenodo.24981298)

## Build and verify

Run from the repository root with Tectonic and Python 3.8 or later. The verifier uses only the Python standard library and a single interpreter thread.

```sh
tectonic -X compile paper/s_avoiding_edge_coloring.tex
OMP_NUM_THREADS=1 python3 -B verification/verify_all.py
```

The second command prints the table values and ends with `All finite checks passed.` To inspect the membership columns and verdict of every labeled-clique orbit, run `python3 -B verification/verify_counterexamples.py --orbits`.

| Finite check | Coverage |
| --- | --- |
| Hub obstruction and construction | Both assignments for $s=1,2,3,8$. Matching capacities and explicit proper colorings at the claimed palette sizes. |
| Clique orbits | $K_2,K_3,K_4$ with $s=1,2$, both at $\Delta+2s$ and one below. At $s=2$ on $K_4$, 14 of 132 orbits fail at six colors and 0 of 138 fail at seven. |
| Ranked sweeps | 2,401 assignments on each of two four-cycle seeds, plus 384 static and 192 live multipartite cases. Real moves and final named palettes are checked. |
| Discharge and partition | 4,800 incidence profiles. For $s=2$ on simple graphs, the partition overheads over $\Delta$ are 1,874 and 219,685 at $10^6$ and $10^{12}$, respectively. |
| Mutable colors | Five tree parameters. The largest tree has 237,552,661 vertices and 4,060 size-three supports. Identical subtrees share computations. Three smaller trees also have full seed and kick replays. |
| Other obstructions | Odd-set parity certificates, failures of frozen walks on replay, blocked centered fans, two-label saturation, closed sets of heads, distance bounds and changing-center completions. |

The unbounded families, discharge criteria and asymptotic estimates have mathematical proofs in the paper. The finite suite tests the displayed examples, counting rules, integer budgets and constructive procedures.

## Citation and licenses

Release 1.0.0 is dated December 9, 2026. The preferred citation and corresponding author's contact are in [CITATION.cff](CITATION.cff). The [InvenioRDM metadata](.zenodo.json) describe the preprint.

The manuscript, README and citation materials are licensed under CC BY 4.0. The verification software is licensed under MIT. [License terms](LICENSE)

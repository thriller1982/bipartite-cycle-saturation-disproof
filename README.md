# Counterexamples to bipartite \(C_8\) and \(C_{10}\) saturation equalities

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24894222.svg)](https://doi.org/10.5281/zenodo.24894222)

Author: [thriller1982](https://github.com/thriller1982) · [GitHub repository](https://github.com/thriller1982/bipartite-cycle-saturation-disproof) · [v1.0.0 release](https://github.com/thriller1982/bipartite-cycle-saturation-disproof/releases/tag/v1.0.0)

Two Lean kernel-checked theorems (Init only, --trust=0) refute the proposed complete bipartite saturation equalities for the eight- and ten-cycle. A separate optional computation checks graphs with at most 14 edges in K(6,6); it is not a Lean theorem.

| Forbidden cycle | Host | Number of edges in the constructed spanning saturated subgraph | Equality predicted in Conjecture 6.2 |
|---|---|---:|---:|
| \(C_8\) | \(K_{n_1,n_2}\), \(n_1,n_2\ge6\) | \(n_1+n_2+3\) | \(n_1+n_2+5\) |
| \(C_{10}\) | \(K_{n_1,n_2}\), \(n_1,n_2\ge7\) | \(n_1+n_2+7\) | \(n_1+n_2+11\) |

Both existence results refute equality in [Xu–He–Lu, arXiv:2410.11194v2, Conjecture 6.2](https://arxiv.org/pdf/2410.11194v2) at the indicated lengths; their Theorem 1.1 remains a valid upper bound. These are not exact minimum theorems. See [English PDF](paper-en.pdf), [中文论文](paper-zh.pdf), and [independent review](REVIEW.md).

## Clean verification

From a PowerShell 7 prompt here, run:

    .\verify.ps1 -Clean

This branch pins Lean 4.35.0-rc2. Use that toolchain on PATH or pass an explicit -LeanSetup. The script also accepts -Python. It compiles each module directly under -j1 -M1024 --trust=0, rejects forbidden source constructs and external imports, audits the declarations, and runs an independent Python 3 standard-library checker. It waits for another Lean invocation to finish instead of terminating it. Peak working sets and logs go under .build-logs. The only underlying Lean library is Init.

- Each of C8/ and C10/ has Model, Seed, Core, Leaf and Main modules for the host, explicit path witnesses, structural cycle exclusion, leaf cloning, and the full-range construction. Entry points: C8.c8_saturation_disproof and C10.c10_saturation_disproof.
- Audit.lean covers both full-range results and individually checks dependency reports for all 21 seven-edge and 28 nine-edge path proofs.
- check.py independently checks the seed data and a selection of grown graphs; optional-check.cjs preserves the separate exhaustive search at up to 14 edges for \(K_{6,6}\). That lower-bound computation is not a Lean theorem and is not run by the default verification.
- BUILD-RESULTS.md records the original v1.0.0 compiler, independent test and PDF verification. SHA256SUMS.txt: digests of the deliverables, not temporary outputs.

Palomar compares both main declarations in Challenge.lean and Solution.lean using comparator.json.

For PDF reproduction use XeLaTeX twice per source; Chinese requires xeCJK and SimSun. For example, after creating .paper-build:

    xelatex --disable-installer -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error -output-directory=.paper-build paper-en.tex
    xelatex --disable-installer -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error -output-directory=.paper-build paper-zh.tex

## License

The first-party source code, original documentation, manuscripts (TeX), and PDFs in this `palomar` submission snapshot are licensed under the root [MIT License](LICENSE). The historical `v1.0.0` and Zenodo archives retain their original release notices.

### Third-party material

- `paper-en.pdf` and `paper-zh.pdf` contain subsets of Latin Modern fonts under the [GUST Font License](https://ctan.org/pkg/lm) and Computer Modern fonts from AMS Fonts under the [SIL Open Font License 1.1](https://ctan.org/tex-archive/fonts/amsfonts).
- `paper-zh.pdf` also embeds a SimSun subset under the [Windows font document-embedding terms](https://learn.microsoft.com/en-us/typography/fonts/font-faq).

## Citation

Cite the v1.0.0 source code and bilingual papers using the Zenodo version DOI [10.5281/zenodo.24894222](https://doi.org/10.5281/zenodo.24894222).

## How to cite

**thriller1982** ([ORCID 0009-0005-9968-512X](https://orcid.org/0009-0005-9968-512X)). Cite the archived version via [DOI 10.5281/zenodo.24894222](https://doi.org/10.5281/zenodo.24894222) or use [CITATION.cff](CITATION.cff).

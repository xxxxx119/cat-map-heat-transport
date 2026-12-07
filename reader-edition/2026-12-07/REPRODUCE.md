# Reproducing the reader edition

## Requirements

Use a LaTeX distribution with pdfLaTeX, XeLaTeX, Latin Modern, the usual AMS packages, `microtype`, `geometry`, `booktabs`, `longtable`, `enumitem`, `fancyhdr`, `hyperref`, and `cleveref`. The Japanese guide also requires the installed fonts **Noto Serif CJK JP** and **Noto Sans CJK JP**. It uses `xeCJK` when available and otherwise falls back to XeTeX's Japanese line-breaking support.

## Build the two PDFs

From the package root, create `build/`, then enter `paper/`:

```sh
mkdir -p build
cd paper
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=../build H2PATH_Reader_Edition.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=../build H2PATH_Reader_Edition.tex
xelatex -interaction=nonstopmode -halt-on-error -output-directory=../build H2PATH_Reading_Guide_JA.tex
xelatex -interaction=nonstopmode -halt-on-error -output-directory=../build H2PATH_Reading_Guide_JA.tex
```

The included PDFs have 30 and 6 pages, respectively. Different TeX/font versions may change line breaks, metadata, or PDF bytes. A fresh compilation is therefore not required to match the original PDF hash. It must have resolved references, intact formulas, and the same mathematical text.

## Verify the downloaded package

Run from the package root:

```sh
python verify_manifest.py
```

The checker compares file sizes and SHA-256 hashes against `MANIFEST.json`. The manifest does not list itself. A successful comparison establishes that the packaged files have not changed; it does not certify their mathematical assertions.

## Optional finite algebra check

With Python and SymPy installed, run:

```sh
python review/mean_response_algebra_check.py
```

This reproduces exact finite polynomial checks of the identities used in the mean-response section, including systems of sizes N = 3, 4, 5 and the two Green-function coefficient identities. It is a transcription diagnostic, not a proof for all N or a test of the coupling law. The included result records 29 exact-zero checks. This script writes its result beside itself.

## What was not rerun

The Lean development is not included in this small reading package and was not rebuilt for the reader edition. The paper links to the original formal-scope statement and sources. Likewise, none of the external strong-approximation theorems was re-proved or formalized by this packaging step.

## Editorial verification record

`review/document_checks.json` records the source labels, citations, PDF page counts, text extraction, page-boundary checks, and LaTeX warning scan. `review/visual_check.txt` records the human-facing visual inspection of rendered pages. `review/source_preservation.json` records comparison of all 334 pinned original source files with a fresh archive download. These are separate from mathematical peer review.

## Reader edition 2 checks

`review/reset_revision/reset_algebra_check.py` and its JSON output record exact algebra, finite reset-synchronization diagnostics, and preservation of the frozen source tree and downstream proof. The preservation part needs the baseline files in the local working copy; those historical backup files are not duplicated in the small review package. The JSON record states the checked scope. The finite reset checks are not a proof of Haar law or the final dynamic LLN.

This is Reader edition 2, dated 7 December 2026, version public-v3, DOI https://doi.org/10.5281/zenodo.24942107. The source and log records from the previous edition remain distinguishable from the new document builds. Document publication does not extend the archived formal-verification scope.

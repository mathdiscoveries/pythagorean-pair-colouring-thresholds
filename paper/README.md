# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation and verification script for 'Exact finite colouring thresholds for Pythagorean pairs and leg pairs'. | Sections 1, 2, 3, 4, 7 | 1 s |
| `paper/figures/make_figures.py` | Generate publication-grade 300-DPI figures for 'Exact finite colouring thresholds for Pythagorean pairs and leg pairs'. | Section 7 | 3 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The timed runs used Python 3.11.2.
The Python import scan found matplotlib, numpy.

A folder that the paper names is here inside `paper/`: `data/` is `paper/data/`.

The paper also names files that are not here. Not complete, or not here at all: `data/`.

These files belong to the edition 2026-12-31-v4 of the paper.
<!-- One edition, two numbers: readers count the editions that were published, the folder below is numbered by draft. -->
<!-- edition folder 2026-12-31-v6 -->

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `compute.py`: the name of the file format it writes is `paper-numbers-v1`; nothing else differs. SHA-256 of the original: `893d1b3aebe792a83639960935a6861a8e70da3d7dfc0015391dab9b27ada7d9`; of this copy: `ad7760e12fabb108f881ea8e8d7dd0de7852eac6ea6ca43faa134a3c700c18aa`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `f2f59fcbc6d7a22b6a4f2788fba2d50cb81e33aa49e224cce9eba249f6eddd59`; of this copy: `e9a44b2cd2ec96ef5bff3ecb1b613cd44f812ff6f25daa84b22ba78f4632fb1a`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.

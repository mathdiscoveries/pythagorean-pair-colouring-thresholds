# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation and verification script for 'Exact finite colouring thresholds for Pythagorean pairs and leg pairs'. | Sections 1, 2, 3, 4, 7 | 1 s |
| `paper/figures/make_figures.py` | Generate publication-grade 300-DPI figures for 'Exact finite colouring thresholds for Pythagorean pairs and leg pairs'. | Section 7 | 3 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

A folder that the paper names is here inside `paper/`: `data/` is `paper/data/`.

The paper also names files that are not here. Not complete, or not here at all: `data/`.

These files belong to the edition 2026-12-28-v5 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `compute.py`: the name of the file format it writes is `paper-numbers-v1`; nothing else differs. SHA-256 of the original: `893d1b3aebe792a83639960935a6861a8e70da3d7dfc0015391dab9b27ada7d9`; of this copy: `ad7760e12fabb108f881ea8e8d7dd0de7852eac6ea6ca43faa134a3c700c18aa`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `f2f59fcbc6d7a22b6a4f2788fba2d50cb81e33aa49e224cce9eba249f6eddd59`; of this copy: `e9a44b2cd2ec96ef5bff3ecb1b613cd44f812ff6f25daa84b22ba78f4632fb1a`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.

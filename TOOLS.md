# Pinned tool versions

| Tool | Version | Source | sha256 |
|---|---|---|---|
| Isabelle | Isabelle2026 (Linux x86_64) | https://dists.isabelle.cit.tum.de/dist/Isabelle2026_linux.tar.gz?token=Isabelle (mirror of isabelle.in.tum.de/dist) | 858c995b32216b3876bf395c3be843147d1f1eee404bc6c958d7534ee335e48d |

CI downloads the tarball and checks this hash before it builds anything.

## First-order provers (TPTP mirror, docs/tptp-mirror.md)

Taken from the contrib directory of the Isabelle2026 tarball above, so they are pinned by its hash. They are the binaries Sledgehammer calls; the mirror's independence lies in its translation, not in the provers.

| Tool | Version string (`--version`) | Path in the tarball | sha256 of the binary |
|---|---|---|---|
| Vampire | Vampire 4.8 HO - Sledgehammer schedules (2023-10-19) | Isabelle2026/contrib/vampire-4.8-2/x86_64-linux/vampire | 94dfde5511467e50a1db553fd6014379bcd0d60b1cb4990acfc8af6356d9f63d |
| E | E 3.2.5-ho Puttabong Moondrop (be41955555b56c9616992a99fe1643de343b212c) | Isabelle2026/contrib/e-3.2/x86_64-linux/eprover | 4613703c9f0fd651607d1d603b8d49e464833192094d7fc03bb4b244399146df |

Options used: Vampire `--mode casc` (refutations), `--saturation_algorithm fmb` (finite models), `--mode casc_sat` (controls); E `--auto -s`. The time limit of each run is stored with its record in `results/tptp_mirror.jsonl`. cvc5 1.3.4, also bundled, does not read TPTP and is not used.

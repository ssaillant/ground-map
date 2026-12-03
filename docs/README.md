Two pages here are generated and must not be edited by hand: `results.md` (by `scripts/summarize.py`, from `results/` and the registry) and `index.md` (by `scripts/index.py`, from the registry and `results/isabelle_models.jsonl`). CI regenerates both and fails if the committed pages differ.

The other pages are hand-written reports and records. Each states its date, the registry version it read, and what was decided afterwards:

- `audit-2026-11-27.md`: independent audit of the registry against the sources (registry 0.2.1-draft), and the repairs of 0.3.0–0.3.2.
- `audit-reconstructions-2026-12-02.md`: audit of the argument reconstructions (registry 0.9.6-draft).
- `korbmacher-2018b.md`: Korbmacher 2018b read against the registry (decision D10, findings F20–F25).
- `tptp-mirror.md`: what the first-order mirror is, what it checks and where it loses fidelity; its results are in the generated `tptp-mirror-results.md`.

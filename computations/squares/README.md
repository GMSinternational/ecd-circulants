# Tables and scripts for `docs/r2/`

Files used by the computer-assisted proof for degree 8 ([docs/r2/README.md](../../docs/r2/README.md)). Run the scripts in this directory (Python 3, NumPy, OR-Tools).

- Tables: `shapes_all.json`, `square_columns.jsonl`, `special_cases.txt.gz`, `special_squares.jsonl.gz`, `c13.json`, `seven.json`.
  A line `n x1 x2 x3 a d p q s t` of `special_cases.txt.gz` says that the set `{x1, x2, x3, a}` modulo `d` is, up to a unit, the pairs `{p, q}` and `{s, t}`.
  A line `[d, p, q, s, t, V, W]` of `special_squares.jsonl.gz` lists the corners `v` and `w` of the squares.
- Checks: `check_squares.py` (`shapes`, `columns`, `special PART NPARTS`, `c13`, `seven`), `crosscheck.py N ...`, `endtoend.py SEED COUNT`.
- Search: `shapes_all.py`, `square_columns.py`, `square_special.py`, `special_n.py`, `tm_cover.py`, `c13.py`.
  `square_columns.py PART NPARTS` and `square_special.py PART NPARTS` write one file per part; the published tables are these parts joined.
  `seven.json` was found with `computations/general/gen_base_tables.py`.

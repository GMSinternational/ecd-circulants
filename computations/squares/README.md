# Tables and checks for `docs/r2/`

Files used by the proof for degree 8 ([docs/r2/README.md](../../docs/r2/README.md)). Run the scripts in this directory.

- `columns.json`: the table of Lemma 5. `S` lists the `(c, y)`, `T` the `w_0, w_1, w_2`.
- `seven.json`: the tables for `m = 7`, found with `computations/general/gen_base_tables.py`. For column `c` and row `y`, the
  characters `4(7c + y) + i`, `i = 0, 1, 2, 3`, are the digits `2 * class + side` of the edges of the jumps `q, 2q, 3q, a` starting there.
- `column_tables.py`: the search for the 70 tables of `EcdCirculants/Instances/ColumnTables.lean` (needs OR-Tools).
- `small_certs.py`: selects the 104 certificates of `EcdCirculants/Instances/SmallCerts.lean`.
- `check.py`: checks all tables and the case analysis (Python 3 only, a few seconds).
- `endtoend.py SEED COUNT`: builds and checks colourings for random jump sets (needs OR-Tools).

The first version of this directory (commit of 23 December 2026) proved the same statement with truth-mines #235, a list of 942
shapes and tables for 502,350 further sets. Lemmas 3 and 4 replaced them.

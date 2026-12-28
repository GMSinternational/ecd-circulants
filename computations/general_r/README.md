# Computations for general `r`

- `placement_r.py`: numerical test of the placement of 4-cycles for `r` pairs.
- `block_square.py`: CP-SAT search for colourings of `C_m(J)`, `|J| = 2s`, whose last class is one 4-cycle. Every solution is rechecked.
- `mk_small_blocks.py`: writes `EcdCirculants/Instances/BlockTables.lean` (orders 9, 11, 13, 15, all 56 sets of 4 jumps).
- `quad_certs.py`, `quad_certs.jsonl`: one colouring for each of the 391 classes of connected 4-sets, orders 17 to 31.
- `mk_quad.py`: writes `EcdCirculants/Instances/Quad17.lean` to `Quad31.lean` from `quad_certs.jsonl`.
- `residual_r3.py`: number of connected 6-sets left by the theorems, for given `n`.
- `large_r3.py`: the orders of six jumps for which the theorems leave something, for all `n`. It led to the bound 3360 in the first version of Theorem 13.
- `left_r3.py`: numerical test, on one random jump set per multiset of orders, that the 4-cycles can also be placed for the sets with six orders at most 31 that the theorems leave.
- `pack_table.py`: writes `EcdCirculants/Instances/PackA.lean` to `PackH.lean` and `PackEasy.lean`. For every odd `n` from 17 to 465 and `n = 945` it finds combinations of orders for which the 4-cycles can be placed by first fit, such that all sets of six jumps are covered.
- `strong_table.py`: writes `EcdCirculants/Instances/StrongA.lean` to `StrongH.lean` and `StrongEasy.lean`, the data for the property `AvoidsTwo` (Theorem 15) with six jumps, for every odd `n` from 25 to 465 and `n = 945`. It uses functions of `pack_table.py`.
- `types_r4.py`: exploration for `r = 4`. It counts the combinations of eight orders that are left by sufficient conditions on the orders alone. No proof uses it.

The Lean files check the tables and the coverage again in the kernel. The scripts are not part of the proof.

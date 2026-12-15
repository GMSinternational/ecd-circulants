"""Generate the Lean proof of one family from its position table (strings) and constant values."""
import sys
def fin(k): return f'({k} : Fin 3)'
def gen(name, doc, hyps, sA, tB, p, q, pp, qq, bits, EA, EB, L, vals, hLproofs, squares):
    x1, x2, y1, y2 = bits
    EAs = '{' + ', '.join(EA) + '}'; EBs = '{' + ', '.join(EB) + '}'
    Ls = '{' + ', '.join(f'({i}, {j})' for i, j in L) + '}'
    clsA = f'clsS {sA} ({p}) ({q}) {x1} {x2}'; clsB = f'clsS {tB} ({pp}) ({qq}) {y1} {y2}'
    out = []
    w = out.append
    w(f'set_option maxHeartbeats 4000000 in')
    w(f'/-- {doc} -/')
    w(f'def {name} {{a b : ℕ}} (hab : a ≠ b) (ua ub : (ZMod n)ˣ) (hua : (ua : ZMod n) = a)')
    w(f'    (hub : (ub : ZMod n) = b) (s t : ℕ) (hsab : (s : ZMod n) * a = b)')
    w(f'    (hst : (s : ZMod n) * t = 1)')
    for h in hyps: w(f'    ({h})')
    w(f'    : PairColouring n (a, b) {{0, (a : ZMod n), (a : ZMod n) + b, (b : ZMod n)}} := by')
    w(f'  classical')
    w(f'  have hn0 : (n : ZMod n) = 0 := ZMod.natCast_self n')
    w(f'  refine straightColouringPos hab ua ub hua hub s t ({p}) ({q}) ({pp}) ({qq}) {x1} {x2} {y1} {y2} hsab')
    w(f'    {EAs} {EBs} {Ls} _ ?_ ?_ ?_ ?_ ?_')
    alts = ' | '.join(['rfl'] * len(L))
    # hL
    w(f'  · intro ij h')
    w(f'    simp only [Finset.mem_insert, Finset.mem_singleton] at h')
    w(f'    rcases h with {alts}')
    w(f'    all_goals dsimp only')
    for (i, j), pr in zip(L, hLproofs):
        w(f'    · refine ⟨by omega, by omega, ?_⟩')
        w(f'      {pr}')
    # hQ and hS share the value computation
    for part in ('Q', 'S'):
        if part == 'Q': w(f'  · intro ij h')
        else: w(f'  · intro ij h h2')
        w(f'    simp only [Finset.mem_insert, Finset.mem_singleton] at h')
        w(f'    rcases h with {alts}')
        w(f'    all_goals dsimp only' + (' at h2 ⊢' if part == 'S' else ''))
        for idx, ((i, j), v) in enumerate(zip(L, vals)):
            pi = 'n - 1' if i == '0' else f'{i} - 1'
            pj = 'n - 1' if j == '0' else f'{j} - 1'
            prf = lambda x: 'simp [prevPos]' if x == '0' else 'unfold prevPos; rw [if_neg (by omega)]'
            w(f'    · have pI : prevPos n ({i}) = {pi} := by {prf(i)}')
            w(f'      have pJ : prevPos n ({j}) = {pj} := by {prf(j)}')
            w(f'      simp only [pI, pJ]')
            args = [(clsA, i), (clsA, pi), (clsB, j), (clsB, pj)]
            for k, ((cl, arg), (c, m)) in enumerate(zip(args, v)):
                w(f'      have c{k} : {cl} ({arg}) = {fin(c)} := by cls_tac')
            if part == 'Q':
                mem = [(i, EAs, v[0][1]), (pi, EAs, v[1][1]), (j, EBs, not v[2][1]), (pj, EBs, not v[3][1])]
                for k, (arg, E, b) in enumerate(mem):
                    w(f'      have m{k} : decide (({arg}) ∈ ({E} : Finset ℕ)) = {str(b).lower()} := by mem_tac')
                w(f'      rw [c0, c1, c2, c3, m0, m1, m2, m3]; decide')
            else:
                if idx in squares:
                    w(f'      {squares[idx]}')
                else:
                    w(f'      rw [c0, c1, c2, c3] at h2; exact absurd h2 (by decide)')
    # hA, hB
    for side, (forb, wit) in (('A', hyps_forb_A), ('B', hyps_forb_B)):
        pass
    return '\n'.join(out)

def gen2(name, doc, hyps, sA, tB, p, q, pp, qq, bits, EA, EB, L, vals, hLproofs, squares, EA1, EB1):
    x1, x2, y1, y2 = bits
    EAs = '{' + ', '.join(EA) + '}'; EBs = '{' + ', '.join(EB) + '}'
    Ls = '{' + ', '.join(f'({i}, {j})' for i, j in L) + '}'
    clsA = f'clsS {sA} ({p}) ({q}) {x1} {x2}'; clsB = f'clsS {tB} ({pp}) ({qq}) {y1} {y2}'
    out = []; w = out.append
    w(f'set_option maxHeartbeats 4000000 in')
    w(f'/-- {doc} -/')
    w(f'def {name} {{a b : ℕ}} (hab : a ≠ b) (ua ub : (ZMod n)ˣ) (hua : (ua : ZMod n) = a)')
    w(f'    (hub : (ub : ZMod n) = b) (s t : ℕ) (hsab : (s : ZMod n) * a = b)')
    w(f'    (hst : (s : ZMod n) * t = 1)')
    for h in hyps: w(f'    ({h})')
    w(f'    : PairColouring n (a, b) {{0, (a : ZMod n), (a : ZMod n) + b, (b : ZMod n)}} := by')
    w(f'  classical')
    w(f'  have hn0 : (n : ZMod n) = 0 := ZMod.natCast_self n')
    w(f'  refine straightColouringPos hab ua ub hua hub s t ({p}) ({q}) ({pp}) ({qq}) {x1} {x2} {y1} {y2} hsab')
    w(f'    {EAs} {EBs} {Ls} _ ?_ ?_ ?_ ?_ ?_')
    alts = ' | '.join(['rfl'] * len(L))
    w(f'  · intro ij h')
    w(f'    simp only [Finset.mem_insert, Finset.mem_singleton] at h')
    w(f'    rcases h with {alts}')
    w(f'    all_goals dsimp only')
    for (i, j), pr in zip(L, hLproofs):
        w(f'    · refine ⟨by omega, by omega, ?_⟩')
        w(f'      {pr}')
    for part in ('Q', 'S'):
        w(f'  · intro ij h' + (' h2' if part == 'S' else ''))
        w(f'    simp only [Finset.mem_insert, Finset.mem_singleton] at h')
        w(f'    rcases h with {alts}')
        w(f'    all_goals dsimp only' + (' at h2 ⊢' if part == 'S' else ''))
        for idx, ((i, j), v) in enumerate(zip(L, vals)):
            if part == 'S' and idx in squares:
                w(f'    · {squares[idx]}'); continue
            pi = 'n - 1' if i == '0' else f'{i} - 1'
            pj = 'n - 1' if j == '0' else f'{j} - 1'
            prf = lambda x: 'simp [prevPos]' if x == '0' else 'unfold prevPos; rw [if_neg (by omega)]'
            w(f'    · have pI : prevPos n ({i}) = {pi} := by {prf(i)}')
            w(f'      have pJ : prevPos n ({j}) = {pj} := by {prf(j)}')
            w(f'      simp only [pI' + (', pJ' if i != j else '') + ']' + (' at h2' if part == 'S' else ''))
            args = [(clsA, i), (clsA, pi), (clsB, j), (clsB, pj)]
            for k, ((cl, arg), (c, m)) in enumerate(zip(args, v)):
                w(f'      have c{k} : {cl} ({arg}) = {fin(c)} := by cls_tac')
            if part == 'Q':
                mem = [(i, EAs, v[0][1]), (pi, EAs, v[1][1]), (j, EBs, not v[2][1]), (pj, EBs, not v[3][1])]
                for k, (arg, E, b) in enumerate(mem):
                    w(f'      have m{k} : decide (({arg}) ∈ ({E} : Finset ℕ)) = {str(b).lower()} := by mem_tac')
                w(f'      rw [c0, c1, c2, c3, m0, m1, m2, m3]; decide')
            else:
                w(f'      rw [c0, c1, c2, c3] at h2; exact absurd h2 (by decide)')
    Li = [i for i, j in L]; Lj = [j for i, j in L]
    for forb, key, other in ((['0', '1', sA, f'{sA} + 1', p, q] + EA + EA1, Li, Lj),
                             (['0', '1', tB, f'{tB} + 1', pp, qq] + EB + EB1, Lj, Li)):
        w(f'  · intro k hk hf')
        w(f'    simp only [ForbA, Finset.mem_insert, Finset.mem_singleton] at hf')
        nA = len(EA) if key is Li else len(EB)
        pat = ' | '.join(['hf'] * 6 + ['(' + ' | '.join(['hf'] * nA) + ')'] * 2)
        w(f'    rcases hf with {pat}')
        for val in forb:
            m = key.index(val)
            pair = f'({val}, {other[m]})' if key is Li else f'({other[m]}, {val})'
            wit = other[m]
            w(f'    · obtain rfl : k = {val} := by omega')
            w(f'      exact ⟨{wit}, by simp⟩')
    return '\n'.join(out)

if __name__ == '__main__':
    L = [('0', '0'), ('1', 't'), ('s', '1'), ('s + 1', 't + 1'), ('2', '2 * t'), ('s + 2', '2 * t + 1'),
         ('3', '3 * t - n'), ('s + 3', '3 * t - n + 1')]
    vals = [((2, False), (0, False), (2, True), (0, True)), ((0, False), (2, False), (2, True), (0, True)),
            ((2, False), (1, False), (1, True), (2, True)), ((0, False), (2, False), (0, True), (2, True)),
            ((0, True), (0, False), (1, False), (1, True)), ((0, True), (0, False), (1, True), (1, False)),
            ((1, False), (0, True), (0, False), (1, True)), ((1, False), (0, True), (1, True), (0, False))]
    sub = None
    hL = ['simp',
          'push_cast; linear_combination (-1 : ZMod n) * hst',
          'push_cast; ring',
          'push_cast; linear_combination (-1 : ZMod n) * hst',
          'push_cast; linear_combination (-2 : ZMod n) * hst',
          'push_cast; linear_combination (-2 : ZMod n) * hst',
          'have e : ((3 * t - n : ℕ) : ZMod n) = 3 * t := by rw [Nat.cast_sub (by omega)]; push_cast; rw [hn0]; ring\n      rw [e]; push_cast; linear_combination (-3 : ZMod n) * hst',
          'have e : ((3 * t - n + 1 : ℕ) : ZMod n) = 3 * t + 1 := by rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; rw [hn0]; ring\n      rw [e]; push_cast; linear_combination (-3 : ZMod n) * hst']
    squares = {0: 'simp', 1: 'simp', 2: 'simp [hsab]', 3: 'push_cast; rw [add_mul, hsab]; simp [add_comm]'}
    hyps = ['hnodd : n % 2 = 1', 'hse : s % 2 = 0', 'hto : t % 2 = 1', 'hs1 : n < 2 * s', 'hs2 : s + 3 < n',
            'ht1 : n + 2 ≤ 3 * t', 'ht2 : 2 * t + 2 ≤ n']
    print(gen2('colourH', 'Case `H`: `s > n/2`, `n/3 < t < n/2`; straight vertices `2, 2 + s` (in `a`-positions).',
               hyps, 's', 't', '2', 's + 2', '2 * t', '2 * t + 1', (0, 0, 1, 0), ['2', 's + 2'], ['3 * t - n', '2 * t'],
               L, vals, hL, squares, ['3', 's + 3'], ['3 * t - n + 1', '2 * t + 1']))

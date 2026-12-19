import sys
from genlean import gen2
sub = 'rw [Nat.cast_sub (by omega)]; push_cast; rw [hn0]; ring'
def cst(expr, val, nsub=1):
    # hn0 step only where n occurs in expr; otherwise it is unused and Lean warns.
    import re
    h = ' (try rw [hn0]);' if re.search(r'\bn\b', expr) else ''
    return f'show (({expr} : ℕ) : ZMod n) = {val} by ' + ' '.join(['rw [Nat.cast_sub (by omega)];'] * nsub) + ' push_cast;' + h + ' ring'
squares = {0: 'simp', 1: 'simp', 2: 'simp [hsab]', 3: 'push_cast; rw [add_mul, hsab]; simp [add_comm]'}
base = ['hnodd : n % 2 = 1', 'hse : s % 2 = 0', 'hto : t % 2 = 1', 'hs0 : 4 ≤ s', 'hs1 : 2 * s < n']
lc = lambda k: f'linear_combination ({k} : ZMod n) * hst'
out = []
# A1: 2t < n
L = [('0', '0'), ('1', 't'), ('s', '1'), ('s + 1', 't + 1'), ('2', '2 * t'), ('n + 2 - s', '2 * t - 1'), ('n + 1 - s', 't - 1')]
V = None
import io, contextlib, math, collections
with contextlib.redirect_stdout(io.StringIO()):
    from famA import famA_left, famA_left2
    from const import vals
def pattern(F, cond):
    for n in range(41, 201, 2):
        for s in range(4, n, 2):
            if math.gcd(s, n) != 1 or 2 * s > n: continue
            t = pow(s, -1, n)
            if t % 2 == 1 and cond(n, s, t): return vals(n, s, t, F(n, s, t))
v1 = pattern(famA_left, lambda n, s, t: 2 * t < n)
hL = ['simp', 'push_cast; ' + lc(-1), 'push_cast; ring', 'push_cast; ' + lc(-1), 'push_cast; ' + lc(-2),
      f'rw [{cst("n + 2 - s", "2 - s")}, {cst("2 * t - 1", "2 * t - 1")}]; ' + lc(-2),
      f'rw [{cst("n + 1 - s", "1 - s")}, {cst("t - 1", "t - 1")}]; ' + lc(-1)]
out.append(gen2('colourA1', 'Case `A`, `t < n/2`: `4 ≤ s < n/2`; straight vertices `2, 2 - s`.',
    base + ['ht0 : 3 ≤ t', 'ht1 : 2 * t < n'], 's', 't', '2', 'n + 2 - s', '2 * t', '2 * t - 1', (0, 1, 1, 1),
    ['1', 'n + 1 - s'], ['t - 1', '2 * t - 1'], L, v1, hL, squares, ['2', 'n + 2 - s'], ['t', '2 * t']))
L2 = [('0', '0'), ('1', 't'), ('s', '1'), ('s + 1', 't + 1'), ('2', '2 * t - n'), ('n + 2 - s', '2 * t - n - 1'), ('n + 1 - s', 't - 1')]
v2 = pattern(famA_left2, lambda n, s, t: 2 * t > n)
hL2 = ['simp', 'push_cast; ' + lc(-1), 'push_cast; ring', 'push_cast; ' + lc(-1),
       f'rw [{cst("2 * t - n", "2 * t")}]; ' + lc(-2),
       f'rw [{cst("n + 2 - s", "2 - s")}, {cst("2 * t - n - 1", "2 * t - 1", 2)}]; ' + lc(-2),
       f'rw [{cst("n + 1 - s", "1 - s")}, {cst("t - 1", "t - 1")}]; ' + lc(-1)]
out.append(gen2('colourA2', 'Case `A`, `t > n/2`: `4 ≤ s < n/2`; straight vertices `2, 2 - s`.',
    base + ['ht0 : n + 3 ≤ 2 * t', 'ht1 : t + 2 ≤ n'], 's', 't', '2', 'n + 2 - s', '2 * t - n', '2 * t - n - 1', (0, 1, 1, 1),
    ['1', 'n + 1 - s'], ['t - 1', '2 * t - n - 1'], L2, v2, hL2, squares, ['2', 'n + 2 - s'], ['t', '2 * t - n']))
print('import EcdCirculants.Straight\n\nnamespace EcdCirculants\n\nsection\n\nvariable {n : ℕ} [NeZero n]\n')
print('\n\n'.join(out))
print('\nend\n\nend EcdCirculants')

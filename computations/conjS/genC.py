import io, contextlib
from genlean import gen2
with contextlib.redirect_stdout(io.StringIO()):
    from genA import cst as cstA, squares, lc
# in case C every cast ends in '- n', where the hn0 step is always needed
cst = lambda e, v: cstA(e, v).replace('(try rw [hn0])', 'rw [hn0]')
V = (((2, False), (0, False), (2, True), (0, True)), ((0, False), (2, False), (2, True), (0, True)), ((2, False), (0, False), (0, True), (2, True)), ((1, True), (2, False), (1, False), (2, True)), ((0, True), (0, False), (1, True), (1, False)), ((0, False), (0, True), (1, True), (1, False)), ((0, False), (1, True), (1, False), (0, True)))
out = []
for name, wrap, doc, hyps in (('colourC2', False, 'Case `C`, `s = 2`; straight vertices `1 + 2s, 2 + 2s`.',
                               ['hnodd : n % 2 = 1', 'hs : s = 2', 'hse : s % 2 = 0', 'hto : t % 2 = 1', 'hn : 7 ≤ n', 'ht : 2 * t = n + 1']),
                              ('colourCbig', True, 'Case `C`, `s > n/2`, `t > n/2`; straight vertices `1 + 2s, 2 + 2s`.',
                               ['hnodd : n % 2 = 1', 'hse : s % 2 = 0', 'hto : t % 2 = 1', 'hs1 : n < 2 * s', 'hs2 : s + 2 < n',
                                'ht1 : n < 2 * t', 'ht2 : t + 2 < n'])):
    w = ' - n' if wrap else ''
    A1, A2 = f'2 * s + 1{w}', f'2 * s + 2{w}'
    L = [('0', '0'), ('1', 't'), ('s', '1'), ('s + 1', 't + 1'), (A1, 't + 2'), (A2, '2 * t + 2 - n'), ('s + 2', '2 * t + 1 - n')]
    ca = (lambda e, v: f'{cst(e, v)}, ') if wrap else (lambda e, v: '')
    hL = ['simp', 'push_cast; ' + lc(-1), 'push_cast; ring', 'push_cast; ' + lc(-1),
          f'rw [{ca(A1, "2 * s + 1")}]; push_cast; ' + lc(-1) if wrap else 'push_cast; ' + lc(-1),
          f'rw [{ca(A2, "2 * s + 2")}{cst("2 * t + 2 - n", "2 * t + 2")}]; ' + ('' if wrap else 'push_cast; ') + lc(-2),
          f'rw [{cst("2 * t + 1 - n", "2 * t + 1")}]; push_cast; ' + lc(-2)]
    out.append(gen2(name, doc, hyps, 's', 't', A1, A2, 't + 2', '2 * t + 2 - n', (0, 1, 0, 1),
                    [A1, 's + 1'], ['t + 1', '2 * t + 1 - n'], L, V, hL, squares, [A2, 's + 2'], ['t + 2', '2 * t + 2 - n']))
print('import EcdCirculants.Straight\n\nnamespace EcdCirculants\n\nsection\n\nvariable {n : ℕ} [NeZero n]\n')
print('\n\n'.join(out))
print('\nend\n\nend EcdCirculants')

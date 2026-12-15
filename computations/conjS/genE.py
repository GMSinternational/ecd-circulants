from genlean import gen2
L = [('0', '0'), ('1', 't'), ('s', '1'), ('s + 1', 't + 1'), ('2', '2 * t'), ('s + 3', '3 * t + 1'),
     ('3', '3 * t'), ('s + 2', '2 * t + 1')]
vals = (((2, False), (0, False), (2, True), (0, True)), ((0, False), (2, False), (2, True), (0, True)), ((2, False), (1, False), (1, True), (2, True)), ((0, False), (2, False), (0, True), (2, True)), ((0, True), (0, False), (1, False), (1, True)), ((1, False), (1, True), (0, True), (0, False)), ((1, False), (0, True), (0, False), (1, True)), ((1, True), (0, False), (0, True), (1, False)))
lc = lambda k: f'push_cast; linear_combination ({k} : ZMod n) * hst'
hL = ['simp', lc(-1), 'push_cast; ring', lc(-1), lc(-2), lc(-3), lc(-3), lc(-2)]
squares = {0: 'simp', 1: 'simp', 2: 'simp [hsab]', 3: 'push_cast; rw [add_mul, hsab]; simp [add_comm]'}
hyps = ['hnodd : n % 2 = 1', 'hse : s % 2 = 0', 'hto : t % 2 = 1', 'hs1 : n < 2 * s', 'hs2 : s + 3 < n',
        'ht0 : 3 ≤ t', 'ht1 : 3 * t + 2 ≤ n']
print(gen2('colourE', 'Case `E`: `s > n/2`, `t < n/3`; straight vertices `2, 3 + s` (diagonal).',
           hyps, 's', 't', '2', 's + 3', '2 * t', '3 * t + 1', (0, 0, 1, 0), ['2', 's + 2'], ['3 * t', '2 * t'],
           L, vals, hL, squares, ['3', 's + 3'], ['3 * t + 1', '2 * t + 1']))

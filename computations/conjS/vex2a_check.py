"""Independent check of vexpaer's Case 2a colouring of the twisted torus T(d, L; c)
(paper.tex of vexpaer/justsomepaper, section 'Non-Coprime Case'): local condition at every vertex
(each class meets a vertex 0 or 2 times with different marks), every edge coloured once, class-2 support."""
def H(d, L, c, x, y):
    if x == 0: return 0
    if x == d - 2: return 1 if y == 0 else 5 if y in (L - 3, L - 2) else 3 if y == L - 1 else 2
    if x == d - 1: return 4 if y == L - 3 else 1 if y == L - 2 else 5 if y == L - 1 else 3
    if x % 2: return 2 if y == 0 else 3 if y == 1 else 1
    return 0
def V(d, L, c, x, y):
    if x == 0:
        r = (y - c) % L
        return 5 if r == L - 3 else 4 if r == L - 2 else 1 if r == L - 1 else (2 if r % 2 == 0 else 1)
    if x == d - 2: return 4 if y == L - 3 else 2 if y == L - 1 else 3 if y % 2 == 0 else 1
    if x == d - 1: return 4 if y == L - 2 else 2 if y == L - 1 else y % 2
    if x % 2: return 1 if y == 0 else 2 + ((y - 1) % 2)
    return 1 if y == 0 else 2 + ((L - y) % 2)
def check(d, L, c):
    inc = {(x, y): [] for x in range(d) for y in range(L)}
    for x in range(d):
        for y in range(L):
            w = (x + 1, y) if x < d - 1 else (0, (y + c) % L)
            inc[x, y].append(H(d, L, c, x, y)); inc[w].append(H(d, L, c, x, y))
            w = (x, (y + 1) % L)
            inc[x, y].append(V(d, L, c, x, y)); inc[w].append(V(d, L, c, x, y))
    supp = 0
    for v, cs in inc.items():
        for i in range(3):
            k = [z for z in cs if z // 2 == i]
            if len(k) not in (0, 2) or (len(k) == 2 and k[0] == k[1]):
                return f'local fail {v} {cs}'
        if any(z >= 4 for z in cs): supp += 1
    return supp
if __name__ == "__main__":
    bad = []; sup = set()
    for d in range(3, 40, 2):
        for L in range(5, 40, 2):
            for c in range(L):
                r = check(d, L, c)
                if isinstance(r, str): bad.append((d, L, c, r))
                else: sup.add(r)
    print('failures', len(bad), bad[:10], 'supports', sup)

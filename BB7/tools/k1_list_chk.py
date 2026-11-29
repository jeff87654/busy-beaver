"""k1_list_chk.py : an independent plain-Python check of the list rules of Kropitz's K1 (and its siblings K2, K3)
against cell-by-cell simulation.  python3 k1_list_chk.py [TRIALS] [SEED]

At an "RF moment" the head is on the blank cell right of the word, in state F, and the word is

    2 (5+4h) 1^a1 (5+4 j1) 1^a2 ... (5+4 j_(m-1)) 1^am 3 2          (K2: the last cell, left of the head, is 0)

(runs of ones separated by single zeros; 1^a = a single ones; the last item am may be -1, and then the end
"(5+4 j_(m-1)) 1^-1 3 2" is the single run 4 j_(m-1) + 7 followed by 2).  With D(N) = 2N + 9 (D(-1) = 7) and
T_0 = (), T_(j+1) = (separator j, item -1), the rules on the last pair are

    PQ     y >= 5 : [.., y, j, N]        -> [.., y-4, 0, D(N), T_j]
    carry  y = 3  : [.., x, i, 3, j, N]  -> [.., x, i+1, D(N), T_j]       (x, i may be the sentinel "2 (5+4h)")
    halt   y = 1  : [.., x, i, 1, j, N]  -> the machine halts (F reads a 1)
    rebuild       : 2 (5+4h) 1^A 3 2     -> 2 5 1^(9+2h) (4A+7) 2

The script draws random lists, applies the rule, and checks that the literal machine reaches the predicted word at
an RF moment (or halts, for y = 1).  It also checks the start-up: K1 and K2 reach 2 5 1^7 15 2 at step 1616, K3 at
step 1508, and the halting ones count 36 + 4n + 2i + 2j (K2: one less) of [.., (1, i), (1+n, j+1)].
"""
import random, sys

MACH = {'K1': '1RB0LC_1LC1RA_1RE0LD_0RB0LG_1RF0RC_1LG1RZ_0LC1RB',
        'K2': '1RB0LC_1LC1RA_1RE0LD_0RB0LG_0RF0RC_1LA1RZ_0LC1RB',
        'K3': '1RB0LC_1LC1RA_1RE0LD_0RB0LG_1RF0RC_1RA1RZ_0LC1RB'}


def table(m):
    t = {}
    for i, g in enumerate(m.split('_')):
        for b in (0, 1):
            x = g[3 * b:3 * b + 3]
            t[(i, b)] = None if x[2] == 'Z' else (int(x[0]), 1 if x[1] == 'R' else -1, ord(x[2]) - 65)
    return t


def word(h, items, seps, k2):
    """items a1..am, seps j1..j(m-1) -> list of cells (the word, then the head cell is the next one)"""
    runs = [2, 5 + 4 * h]
    for idx, a in enumerate(items):
        last = idx == len(items) - 1
        if last and a == -1:
            runs[-1] = 4 * seps[idx - 1] + 7
            break
        runs += [1] * a
        if not last:
            runs.append(5 + 4 * seps[idx])
    else:
        runs.append(3)
    runs.append(2)
    cells = []
    for r in runs:
        cells += [1] * r + [0]
    cells.pop()
    if k2:
        cells[-1] = 0
    return cells


def step_list(h, items, seps):
    """one rule; returns ('A', h, items, seps) or ('HALT',)"""
    if len(items) == 1:
        return ('A', 0, [9 + 2 * h, -1], [items[0]])
    y, j, N = items[-2], seps[-1], items[-1]
    D = 2 * N + 9
    tail_i, tail_s = ([D, -1], [j - 1]) if j >= 1 else ([D], [])
    if y >= 5:
        return ('A', h, items[:-2] + [y - 4] + tail_i, seps[:-1] + [0] + tail_s)
    if y == 3:
        if len(items) >= 3:
            return ('A', h, items[:-2] + tail_i, seps[:-2] + [seps[-2] + 1] + tail_s)
        return ('A', h + 1, tail_i, tail_s)
    return ('HALT',)


def run_to(m, cells, target, budget):
    """simulate from head on the cell right of `cells`, state F; return steps when the word equals target at an RF
    moment, ('HALT', ones) on halting, or None"""
    T = table(m)
    tape = dict(enumerate(cells))
    pos, st, hi = len(cells), 5, len(cells)
    tw = tuple(target) if target is not None else None
    for n in range(budget):
        s = tape.get(pos, 0)
        tr = T[(st, s)]
        if tr is None:
            return ('HALT', sum(tape.values()))
        w, d, st = tr
        tape[pos] = w
        pos += d
        if pos > hi:
            hi = pos
            if st == 5 and tw is not None:
                lo = min(k for k, v in tape.items() if v) if any(tape.values()) else 0
                cur = tuple(tape.get(k, 0) for k in range(lo, pos))
                if cur == tw:
                    return n + 1
    return None


def startup(m):
    T = table(m)
    tape, pos, st = {}, 0, 0
    for n in range(1, 5000):
        w, d, st = T[(st, tape.get(pos, 0))]
        tape[pos] = w
        pos += d
        if st == 5 and pos > max(tape):
            lo = min(k for k, v in tape.items() if v)
            cur = [tape.get(k, 0) for k in range(lo, pos)]
            if cur == word(0, [7, -1], [2], False) or cur == word(0, [7, -1], [2], True):
                return n
    return None


def main():
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    rnd = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    bad = 0
    for name, m in MACH.items():
        k2 = name == 'K2'
        n0 = startup(m)
        print('%s start-up reaches 2 5 1^7 15 2 at step %s' % (name, n0))
        bad += n0 != {'K1': 1616, 'K2': 1616, 'K3': 1508}[name]
        ok = halts = counted = 0
        for _ in range(trials):
            ln = rnd.randint(1, 4)
            items = [rnd.choice([3, 5, 7, 9, 11]) for _ in range(ln)]
            if ln >= 2:
                items[-2] = rnd.choice([1, 3, 5, 7, 9])
                items[-1] = rnd.choice([-1, 1, 3, 7, 9])
            seps = [rnd.randint(0, 3) for _ in range(ln - 1)]
            h = rnd.randint(0, 3)
            nxt = step_list(h, items, seps)
            start = word(h, items, seps, k2)
            if nxt[0] == 'HALT':
                r = run_to(m, start, None, 3_000_000)
                good = isinstance(r, tuple)
                halts += 1
                if good and items[-1] >= 1 and seps[-1] >= 1 and ln == 2:
                    counted += 1
                    n, i, j = items[-1] - 1, h, seps[-1] - 1
                    good = r[1] == 36 + 4 * n + 2 * i + 2 * j - (1 if k2 else 0)
            else:
                r = run_to(m, start, word(*nxt[1:], k2), 3_000_000)
                good = isinstance(r, int)
            ok += good
            if not good:
                bad += 1
                print('  MISMATCH', name, (h, items, seps), '->', nxt, r)
        print('%s: %d of %d random rule instances agree (%d halts, %d with the ones count checked)'
              % (name, ok, trials, halts, counted))
    print('OK' if bad == 0 else 'FAILURES: %d' % bad)
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()

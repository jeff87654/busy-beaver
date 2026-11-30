"""check.py : compile the Q9 proof (BB9/verify_q9) from scratch and run the probe.

    BUSYCOQ=/path/to/busycoq/verify python3 check.py [-j N]

COQC may name a specific coqc (default: coqc on PATH).  Logical paths: lib/ = BB8 (busycoq for 9 states: BB92.v and
Individual92.v, byte-identical to ../verify_c04/lib/, which uses the same name), q9/ = Q9.  Files of one stage are
compiled in parallel (-j N, default 2); per-file coqc output goes to _logs/.  Prints PASS when every file compiles,
probe.v reports seven theorems "Closed under the global context" and no "Axioms:", and no source contains
Admitted / Axiom / admit / Parameter."""
import os, re, subprocess, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
LOGS = HERE / '_logs'
COQC = os.environ.get('COQC', 'coqc')
BUSY = os.environ.get('BUSYCOQ')
STAGES = [['lib/BB92'], ['lib/Individual92'],
          ['q9/Q9Defs', 'q9/Q9AbsMath'],
          ['q9/Q9Start', 'q9/Q9Lem', 'q9/Q9AbsClear'],
          ['q9/Q9Rules', 'q9/Q9AbsEpoch'],
          ['q9/Q9Abstract'], ['q9/Q9Bound2'], ['q9/Q9Statement']]
PROBE, NPROBE = 'probe', 7
FLAGS = ['-Q', str(BUSY), 'BusyCoq', '-Q', 'lib', 'BB8', '-Q', 'q9', 'Q9']
EXTRA = {}
if os.name == 'nt':                       # local runs on Windows: Idle priority, no console windows
    EXTRA['creationflags'] = 0x08000000 | 0x40


def run_stage(names, jobs, times):
    pend, run = list(names), {}
    while pend or run:
        for n, (p, t0, lf) in list(run.items()):
            if p.poll() is not None:
                lf.close()
                del run[n]
                times[n] = time.time() - t0
                print('%-16s exit %d %7.1fs' % (n, p.returncode, times[n]), flush=True)
                if p.returncode != 0:
                    print((LOGS / (n.replace('/', '_') + '.log')).read_text()[-3000:])
                    for q, _, _ in run.values():
                        q.kill()
                    return False
        while pend and len(run) < jobs:
            n = pend.pop(0)
            lf = open(LOGS / (n.replace('/', '_') + '.log'), 'w')
            run[n] = (subprocess.Popen([COQC] + FLAGS + [n + '.v'], cwd=HERE, stdout=lf, stderr=subprocess.STDOUT,
                                       **EXTRA), time.time(), lf)
        time.sleep(0.5)
    return True


def main():
    jobs = 2
    if '-j' in sys.argv:
        jobs = int(sys.argv[sys.argv.index('-j') + 1])
    if not BUSY:
        sys.exit('set BUSYCOQ to the verify/ directory of a busycoq checkout (commit bd2e36f)')
    names = [n for st in STAGES for n in st] + [PROBE]
    bad = [n for n in names
           if re.search(r'\b(Admitted|Axiom|admit|Parameter)\b', (HERE / (n + '.v')).read_text(encoding='utf-8'))]
    if bad:
        sys.exit('FAIL: Admitted/Axiom/admit/Parameter in %s' % bad)
    LOGS.mkdir(exist_ok=True)
    t0, times = time.time(), {}
    for st in STAGES:
        if not run_stage(st, jobs, times):
            sys.exit('FAIL')
    with open(HERE / (PROBE + '.log'), 'w') as lf:
        p = subprocess.Popen([COQC] + FLAGS + [PROBE + '.v'], cwd=HERE, stdout=lf, stderr=subprocess.STDOUT, **EXTRA)
        p.wait()
    log = (HERE / (PROBE + '.log')).read_text()
    closed = log.count('Closed under the global context')
    print('%s: exit %d, %d of %d theorems closed under the global context' % (PROBE, p.returncode, closed, NPROBE))
    ok = p.returncode == 0 and closed == NPROBE and 'Axioms:' not in log
    print('wall %.0f s, sum of file times %.0f s' % (time.time() - t0, sum(times.values())))
    print('PASS' if ok else 'FAIL')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()

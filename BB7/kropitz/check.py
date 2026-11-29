"""check.py : compile the K1 / K2 / K3 proofs (BB7/kropitz) and run the probes.

    BUSYCOQ=/path/to/busycoq/verify python3 check.py [-j N]

COQC may name a specific coqc (default: coqc on PATH).  Logical root BB7 for both BB7/verify (the four shared files
BB72.v, Individual72.v, Defs.v, Uniq.v are compiled there first) and this directory.  Files of one stage are compiled
in parallel (-j N, default 2).  Prints PASS when every file compiles, each of probe.v, probe2.v, probe3.v reports six
theorems "Closed under the global context" and no "Axioms:", and no source here contains Admitted / Axiom / admit /
Parameter."""
import os, re, subprocess, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
VERIFY = HERE.parent / 'verify'
COQC = os.environ.get('COQC', 'coqc')
BUSY = os.environ.get('BUSYCOQ')
RULES = ['PQa', 'Ca', 'PQc', 'YR', 'PQb_in', 'PQb_yz', 'Cb_yz', 'RB_in', 'Hb']
SHARED = [['BB72'], ['Individual72'], ['Defs'], ['Uniq']]          # in ../verify
STAGES = [['KDefs', 'KDefs2', 'KDefs3', 'KFun'],
          ['K_base', 'K2_base', 'K3_base', 'KBound', 'KArrow'],
          ['K_' + r for r in RULES] + ['K2_' + r for r in RULES] + ['K3_' + r for r in RULES],
          ['KAbs', 'KAbs2', 'KAbs3'], ['KRun', 'KRun2', 'KRun3'], ['KInit', 'KInit2', 'KInit3'],
          ['KMain', 'KMain2', 'KMain3'], ['KStatement'], ['KStatement2', 'KStatement3']]
PROBES = ['probe', 'probe2', 'probe3']
FLAGS = ['-Q', str(BUSY), 'BusyCoq', '-Q', str(VERIFY), 'BB7', '-Q', str(HERE), 'BB7']
EXTRA = {}
if os.name == 'nt':                       # local runs on Windows: Idle priority, no console windows
    EXTRA['creationflags'] = 0x08000000 | 0x40


def run_stage(names, cwd, jobs, times, logdir=HERE):
    pend, run = list(names), {}
    while pend or run:
        for n, (p, t0, lf) in list(run.items()):
            if p.poll() is not None:
                lf.close()
                del run[n]
                times[n] = time.time() - t0
                print('%-14s exit %d %7.1fs' % (n, p.returncode, times[n]), flush=True)
                if p.returncode != 0:
                    print((logdir / ('build_' + n + '.log')).read_text()[-3000:])
                    for q, _, _ in run.values():
                        q.kill()
                    return False
        while pend and len(run) < jobs:
            n = pend.pop(0)
            lf = open(logdir / ('build_' + n + '.log'), 'w')
            run[n] = (subprocess.Popen([COQC] + FLAGS + [n + '.v'], cwd=cwd, stdout=lf, stderr=subprocess.STDOUT,
                                       **EXTRA), time.time(), lf)
        time.sleep(0.5)
    return True


def main():
    jobs = 2
    if '-j' in sys.argv:
        jobs = int(sys.argv[sys.argv.index('-j') + 1])
    if not BUSY:
        sys.exit('set BUSYCOQ to the verify/ directory of a busycoq checkout (commit bd2e36f)')
    names = [n for st in STAGES for n in st] + PROBES
    bad = [n for n in names if re.search(r'\b(Admitted|Axiom|admit|Parameter)\b', (HERE / (n + '.v')).read_text(encoding='utf-8'))]
    if bad:
        sys.exit('FAIL: Admitted/Axiom/admit/Parameter in %s' % bad)
    t0, times = time.time(), {}
    for st in SHARED:
        if not run_stage(st, VERIFY, 1, times):
            sys.exit('FAIL')
    for st in STAGES:
        if not run_stage(st, HERE, jobs, times):
            sys.exit('FAIL')
    ok = True
    for pr in PROBES:
        with open(HERE / (pr + '.log'), 'w') as lf:
            p = subprocess.Popen([COQC] + FLAGS + [pr + '.v'], cwd=HERE, stdout=lf, stderr=subprocess.STDOUT, **EXTRA)
            p.wait()
        log = (HERE / (pr + '.log')).read_text()
        closed = log.count('Closed under the global context')
        print('%s: exit %d, %d of 6 theorems closed under the global context' % (pr, p.returncode, closed))
        ok = ok and p.returncode == 0 and closed == 6 and 'Axioms:' not in log
    print('wall %.0f s, sum of file times %.0f s' % (time.time() - t0, sum(times.values())))
    print('PASS' if ok else 'FAIL')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()

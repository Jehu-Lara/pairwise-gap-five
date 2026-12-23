"""Compiles lean/core from scratch with Lean 4.27.0, without Lake and without Mathlib.
Usage: python build_core.py PATH_TO_LEAN OUTPUT_FOLDER [processes]
Fails if a file does not compile, if a forbidden word or a nonstandard axiom appears,
or if one of the files in lean/altered is accepted."""
import concurrent.futures as cf, json, re, shutil, subprocess, sys, threading, time
from pathlib import Path
lean, out = sys.argv[1], Path(sys.argv[2]).resolve()
jobs = int(sys.argv[3]) if len(sys.argv) > 3 else 2
here = Path(__file__).resolve().parent
out.mkdir(parents=True, exist_ok=True)
if any(out.iterdir()): sys.exit('the output folder must be empty')
import os
F = {p.stem: p for p in (here/'core').glob('*.lean')}
M = {p.stem: p for p in (here/'altered').glob('*.lean')}
for p in [*F.values(), *M.values()]: shutil.copyfile(p, out/p.name)
text = {n: p.read_text(encoding='utf-8') for n, p in {**F, **M}.items()}
dep = {n: [x for x in re.findall(r'^import (\w+)', t, re.M) if x in F] for n, t in text.items()}
bad = [n for n in F if re.search(r'\b(sorry|admit|native_decide|unsafe|implemented_by|extern)\b|^\s*axiom\b', text[n], re.M)]
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
done = {n: threading.Event() for n in F}; res = {}; lock = threading.Lock(); t0 = time.time()
def run(n):
    for d in dep[n]:
        done[d].wait()
        if not res[d]['ok']:
            res[n] = dict(name=n, ok=False, code=None, output='missing '+d)
            if n in done: done[n].set()
            return
    t = time.time()
    r = subprocess.run([lean, '-j', '1', '-o', n+'.olean', n+'.lean'], cwd=out, env=dict(os.environ, LEAN_PATH=str(out)),
                       capture_output=True, text=True, encoding='utf-8', errors='replace')
    o = r.stdout + r.stderr
    ax = {a.strip() for g in re.findall(r'depends on axioms: \[([^\]]*)\]', o) for a in g.split(',')}
    res[n] = dict(name=n, ok=r.returncode == 0 and ax <= STANDARD, code=r.returncode, axioms=sorted(ax),
                  seconds=round(time.time()-t, 1), output=o[-300:] if r.returncode else '')
    with lock, open(out/'log.jsonl', 'a', encoding='utf-8') as g: g.write(json.dumps(res[n], ensure_ascii=False)+'\n')
    if n in done: done[n].set()
def level(n): return 1 + max([level(d) for d in dep[n]], default=0)
order = sorted(dep, key=lambda n: (level(n), -len(text[n])))
with cf.ThreadPoolExecutor(jobs) as ex: list(ex.map(run, order))
fail = [n for n in F if not res[n]['ok']]
wrong = [n for n in M if res[n]['code'] in (0, None)]
print(f'files {len(F)}; failures {fail}; forbidden words {bad}; altered files wrongly accepted or not tested {wrong}; {time.time()-t0:.0f} s')
sys.exit(bool(fail or bad or wrong))

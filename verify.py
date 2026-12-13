"""Verify the project with the pinned dependencies."""
import os
import json
from pathlib import Path
import re
import subprocess
if not __debug__:
    raise SystemExit("Run Python without optimization so that all assertions execute.")
root = Path(__file__).resolve().parent
os.chdir(root)
logs = root / '.lake' / 'verification'
logs.mkdir(parents=True, exist_ok=True)
env = dict(os.environ, TMPDIR=str(logs), GIT_OPTIONAL_LOCKS='0')
lake = ['lake']
pin = '56a005855ea17e0b0958f73ec801ae140b0a1679'


def run(label,args,stdin=None):
    r = subprocess.run([*lake,*args],env=env,input=stdin,stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT,text=True)
    (logs/(label+'.log')).write_text(r.stdout)
    print(r.stdout,end='',flush=True)
    r.check_returncode()
    return r.stdout

paths = sorted([*Path('EffectiveGranville').rglob('*.lean'),
    *Path('EffectiveRoth').rglob('*.lean'),*Path('OAI').rglob('*.lean'),
    Path('Solution.lean'),Path('Challenge.lean'),Path('Compare.lean')])
mods = {'.'.join(p.with_suffix('').parts):p for p in paths}
endpoints = ['EffectiveGranville.' + name for name in (
    'effective_granville', 'effective_granville_additive', 'effective_ridout',
    'effective_roth', 'effective_roth_unreduced')]
imports = {}
for m,p in mods.items():
    src = p.read_text()
    assert not p.is_symlink() and re.match(r'(?:(?:--[^\n]*\n|/-(?![!\*]).*?-/|\s)*)module\s',src,re.S),m
    assert len(src.splitlines()) <= 10000,m
    imports[m] = re.findall(r'^(?:(?:public|private|meta) )*import (?:all )?(\S+)',src,re.M)
    if m=='Challenge':
        assert all(i.startswith('Mathlib.') for i in imports[m])
        assert len(src.splitlines()) <= 1000 and p.stat().st_size <= 100*1024
        assert src.count('by sorry') == len(endpoints)
    else:
        assert 'Challenge' not in imports[m]
        assert not re.search(r'\badmit\b',re.sub(r'/-.*?-/', '',src,flags=re.S)),m
        assert not re.search(r'\b(?:sorry|native_decide|sorryAx|ofReduceBool|ofReduceNat)\b',src),m
manifest = json.loads(Path('lake-manifest.json').read_text())
assert next(i['rev'] for i in manifest['packages'] if i['name']=='mathlib') == pin
cfg = json.loads(Path('comparator.json').read_text())
assert set(cfg['permitted_axioms'])=={'propext','Classical.choice','Quot.sound'}
assert cfg['theorem_names'] == endpoints
assert cfg['challenge_module'] == 'Challenge' and cfg['solution_module'] == 'Solution'
for module in ('Challenge', 'Solution'):
    names = re.findall(r'^public theorem (\w+)', mods[module].read_text(), re.M)
    assert ['EffectiveGranville.' + n for n in names] == endpoints
version = run('version',['env','lean','--version']).strip()
assert 'version 4.35.0,' in version

run('proof',['--wfail','build','EffectiveGranville','Solution','EffectiveRoth','OAI'])
challenge = run('challenge',['build','Challenge'])
assert all('declaration uses `sorry`' in line and 'Challenge.lean:' in line
           for line in challenge.splitlines() if 'warning:' in line)
comparison = run('compare',['env','lean','-DautoImplicit=false','-DwarningAsError=true','Compare.lean'])

for name in endpoints:
    assert f'{name} Challenge/Solution Kernel.isDefEq=true' in comparison, name

# An in-memory, full-environment audit (outside module visibility). All project
# source files use module mode. Also load the unused portions of the vendored
# dependency trees here so they receive individual theorem checks.
driver = """import Lean
import Solution
import EffectiveGranville.Audit
import EffectiveRoth.Audit
open Lean
run_meta do
  let env ← getEnv
  if (env.getModuleIdx? `Challenge).isSome then throwError "Challenge leaked into the solution"
  EffectiveGranville.Audit.checkEndpoints
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  for mod in env.header.moduleNames do
    unless (`EffectiveGranville).isPrefixOf mod || (`EffectiveRoth).isPrefixOf mod ||
      (`OAI).isPrefixOf mod || mod == `Solution do continue
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let decls := env.header.moduleData[idx.toNat]!.constants
    let mut checked : Nat := 0
    for decl in decls do
      let n := decl.name
      let axs ← Lean.collectAxioms n
      for ax in axs do
        unless allowed.contains ax do throwError "{n} uses {ax}"
      if let .thmInfo info := decl then
        let .ok ty := Lean.Kernel.check env {} info.value | throwError "kernel rejected {n}"
        unless Lean.Kernel.isDefEqGuarded env {} ty info.type do throwError "type mismatch {n}"
        checked := checked + 1
    logInfo m!"{mod} {decls.size} declarations. Kernel checked {checked} theorems."
run_meta EffectiveGranville.Audit.sweep EffectiveGranville.Audit.endpoints
"""
audit = run('audit',['env','lean','-DautoImplicit=false','-DwarningAsError=true','--stdin'],driver)
for name in endpoints:
    assert f'{name} Kernel.check=true Kernel.isDefEq(' in audit, name
assert f'body traversal {len(endpoints)} roots,' in audit
counts = {m:(int(n),int(t)) for m,n,t in re.findall(
    r'^([\w.]+) (\d+) declarations\. Kernel checked (\d+) theorems\.',audit,re.M)}
assert set(counts) == set(mods)-{'Challenge','Compare'},set(counts)^set(mods)
for name in ['EffectiveGranville.', 'EffectiveRoth.', 'OAI.', 'Solution', '']:
    ns = [m for m in counts if m.startswith(name)]
    print(name or 'All',len(ns),'modules',sum(len(mods[m].read_text().splitlines()) for m in ns),
          'lines',sum(counts[m][0] for m in ns),'declarations',sum(counts[m][1] for m in ns),'proofs')

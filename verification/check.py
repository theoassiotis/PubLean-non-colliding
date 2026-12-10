"""Validate the source inventory, public dependency pins and theorem contracts."""
import argparse
import hashlib
import json
import re
from pathlib import Path
from lean_lex import spans, token_hash, self_test

ROOT = Path(__file__).resolve().parents[1]
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
if not __debug__:
    raise SystemExit('Run Python without optimization.')

def load(name):
    return json.loads((ROOT / name).read_text())

def validate():
    self_test()
    listed = {}
    for line in (ROOT/'verification/files.sha256').read_text().splitlines():
        digest, name = line.split('  ', 1)
        path = ROOT/name
        assert path.resolve().is_relative_to(ROOT) and path.is_file() and not path.is_symlink(), name
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, name
        listed[name] = digest
    actual = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*') if p.is_file()
              and not any(x in {'.lake', '.git', '__pycache__'} for x in p.relative_to(ROOT).parts)}
    assert actual == set(listed)|{'verification/files.sha256'}, sorted(actual ^ (set(listed)|{'verification/files.sha256'}))
    assert not (ROOT/'.github').exists()
    owned = load('verification/lean-sources.json')
    assert set(owned) == {n for n in actual if n.endswith('.lean')}
    holes = []
    modules = {'Bernoulli'} | {'Bernoulli.'+p.stem for p in (ROOT/'Bernoulli').glob('*.lean')}
    modules |= {f'{group}.{role}' for group in ['Collision','Doob','Limits'] for role in ['Challenge','Solution']}
    for name, contract in owned.items():
        text = (ROOT/name).read_text()
        assert token_hash(text) == contract['executable_token_sha256'], name
        code = ''.join(' ' if k == 'comment' else t for k,t in spans(text))
        for imported in re.findall(r'^(?:public )?import (\S+)', code, re.M):
            assert imported in modules or imported.startswith('Mathlib.'), (name, imported)
        for kind, text in spans(text):
            if kind == 'identifier' and text in {'sorry','admit','axiom'}:
                holes.append((name,text))
    assert len(holes) == 8 and all(n.startswith('comparators/') and n.endswith('/Challenge.lean') and w == 'sorry' for n,w in holes), holes
    manifest = load('lake-manifest.json')
    for dep in manifest['packages']:
        assert dep['type'] == 'git' and re.fullmatch('[0-9a-f]{40}', dep['rev']), dep
        assert dep['url'].split('/')[3] in {'leanprover','leanprover-community'}, dep
    ledger = load('verification/statements.json')['statements']
    names = {s['declaration'] for s in ledger}
    configured = set()
    for p in (ROOT/'comparators').glob('*/config.json'):
        config = json.loads(p.read_text())
        assert set(config['permitted_axioms']) == ALLOWED_AXIOMS
        assert not config.get('definition_names')
        configured.update(config['theorem_names'])
    assert configured == names and len(names) == 8
    for s in ledger:
        name = s['declaration'].split('.')[-1]
        for role in ['Challenge','Solution']:
            files = [p for p in (ROOT/'comparators').glob('*/'+role+'.lean') if re.search(r'^theorem '+name+r'\b',p.read_text(),re.M)]
            assert len(files) == 1, name
            text = files[0].read_text(); start = re.search(r'^theorem '+name+r'\b',text,re.M).start()
            signature = text[start:text.index(' :=',start)]
            assert token_hash(signature) == s['signature_token_sha256'], (name, role)
    for name in sorted(actual):
        p = ROOT/name
        if p.suffix != '.md':
            continue
        for link in re.findall(r'\]\(([^)]+)\)',p.read_text()):
            if link.startswith(('https://','http://','#')): continue
            assert (p.parent/link.split('#')[0]).exists(), (p,link)
    for name in sorted(actual):
        p = ROOT/name
        text=p.read_text()
        if p.suffix == '.py': continue
        assert not re.search(r'/(?:home|Users|work[a-z]+)/',text), p
    print(f'PASS: {len(listed)} hashed files, {len(owned)} Lean source contracts, eight statements.')
    print('PASS: imports, pinned public dependencies, isolated challenge holes, documentation links and content scan.')

def axiom_log(path):
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",Path(path).read_text(),re.S)
    required = set(re.findall(r'^#print axioms (\S+)',(ROOT/'verification/Check.lean').read_text(),re.M))
    found=set()
    for name, raw in reports:
        assert {s.strip() for s in raw.split(',') if s.strip()} <= ALLOWED_AXIOMS, (name,raw)
        found.add(name)
    assert required <= found, required-found
    print(f'PASS: {len(required)} required axiom reports.')

if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--axiom-log')
    args=parser.parse_args()
    validate()
    if args.axiom_log: axiom_log(args.axiom_log)

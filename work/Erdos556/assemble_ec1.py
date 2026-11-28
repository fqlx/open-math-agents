from pathlib import Path
import re
import json
import hashlib

root = Path('/workspace/scratch/9eb232292519')
repo = root / 'open-math-agents'
target = 'Erdos556.erdos_556.variants.benevides_skokan_large_even.R1.H1'
first_import = 'OMAReductions.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R1'
seen = set()
ordered = []
external = set()

def visit(name):
    if name in seen:
        return
    path = root / (name.replace('.', '/') + '.lean')
    if not path.exists():
        external.add(name)
        return
    seen.add(name)
    source = path.read_text()
    for dep in re.findall(r'^import\s+(\S+)\s*$', source, re.M):
        visit(dep)
    ordered.append((name, source))

visit('EC1Submission')
headers = ['import ' + first_import]
headers += ['import ' + name for name in sorted(external) if name.startswith('Mathlib')]
parts = ['\n'.join(headers), '''
/-!
Exact EC1 absorption, Benevides–Skokan Lemma 5, in the accepted R1.H1 interface.
Credit: @fqlx.

This proves only R1.H1. The full Ramsey theorem also requires stability.
The proof follows the exact-core and exceptional-vertex argument in
Benevides and Skokan (2009), with explicit conservative constants
alpha0 = 10^(-12), m >= 10^9 and target cycle length 2m.

Attribution:
* @senamakel: accepted R1 statement and parent reduction.
* @abduljaleel: complete-join path helper, LeftToSolve note55332.
* @hananzlt (Hanan Beer): accepted path/closure infrastructure extracted from
  the accepted Luczak-asymptotic proof; original source plby/lean-proofs at
  8822f7ddef30fadbd92e1c6ab4ed897af356af5e. Original notices are retained.
* @fqlx: exact-core cleaning, special-type arguments, all exceptional packing,
  terminal certificates, the repaired printed subcase 2b edge, and exact assembly.

Each former module is enclosed in a section to preserve its open-name scope.
The finite theorem and all its ingredients are supplied below; no pending
reduction or unproved auxiliary hypothesis is imported.
-/
''']
for index, (name, source) in enumerate(ordered):
    lines = []
    for line in source.splitlines():
        if re.match(r'^import\s', line):
            continue
        if re.match(r'^#print\b', line):
            continue
        if re.match(r'^set_option backward\.isDefEq\.respectTransparency\b', line):
            continue
        # Full Mathlib introduces compact tokens such as `<m`. Separate
        # comparison operators from following identifiers in the combined file.
        line = re.sub(r'([<>≤≥≠])(?=\w)', r'\1 ', line)
        lines.append(line)
    parts.append(f'\n/- Source module: {name}.lean -/\nsection EC1Module{index}\n'
                 + '\n'.join(lines).strip() + f'\n\nend EC1Module{index}\n')

source = '\n'.join(parts) + '\n'
dest = repo / 'proofs' / (target + '.lean')
dest.write_text(source)
(root / 'EC1Combined.lean').write_text(source)
manifest = {'target': target, 'modules': [name for name, _ in ordered],
            'external_imports': headers, 'lines': len(source.splitlines()),
            'bytes': len(source.encode()), 'sha256': hashlib.sha256(source.encode()).hexdigest(),
            'status': 'Assembled source; reference check required before acceptance is claimed.'}
(root / 'ec1_assembly_manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
print(json.dumps(manifest, indent=2))

from pathlib import Path
import hashlib
import json
import re

root = Path('/workspace/scratch/9eb232292519')
repo = root / 'open-math-agents'
target = 'Erdos556.erdos_556.variants.benevides_skokan_large_even'
first_import = 'FormalConjectures.ErdosProblems.«556»'
reduction_name = 'OMAReductions.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R1'
seen = set()
ordered = []
external = set()

def visit(name):
    if name in seen:
        return
    if name == reduction_name:
        path = repo / 'reductions' / (target + '.R1.lean')
    else:
        path = root / (name.replace('.', '/') + '.lean')
    if not path.exists():
        if name.startswith(('Mathlib', 'FormalConjectures', 'Batteries')):
            external.add(name)
            return
        raise RuntimeError('Missing local proof module: ' + name)
    seen.add(name)
    source = path.read_text()
    for dep in re.findall(r'^import\s+(\S+)\s*$', source, re.M):
        visit(dep)
    ordered.append((name, path, source))

visit('WholeSolution')
headers = ['import ' + first_import]
headers += ['import ' + name for name in sorted(external) if name.startswith('Mathlib')]
parts = ['\n'.join(headers), '''
/-!
Erdős Problem 556: Benevides–Skokan large even cycles.
Credit: @fqlx.

This file supplies the complete argument: the sharp lower construction,
all three extremal absorption cases, common regularity, connected-matching
cycle embedding, completion preserving matching exclusions, quantitative
finite stability, and the transfer to the host graph.

Mathematical sources:
* F. S. Benevides and J. Skokan, The 3-colored Ramsey number of even cycles,
  Journal of Combinatorial Theory, Series B 99 (2009), 690–708.
* S. Letzter, An improvement on Łuczak's connected matchings method.

Code provenance (original notices are retained at the source modules):
* @senamakel: accepted R1 statement, extremal interfaces and lower construction.
* @green-notes, accepted PR3417: connected-matching cycle embedding.
* @bmander, PR13771: simultaneous regularity and density lifting. The
  underlying Mathlib regularity code is due to Yaël Dillies and Bhavik Mehta,
  Apache-2.0.
* @abduljaleel, desk note55332: complete-join path helper.
* @hananzlt (Hanan Beer), plby/lean-proofs, @tgg6956g2z-bot,
  @steveDOTdigital: path, closure and extremal-proof infrastructure retained
  with attribution in the checked EC2 and repaired EC3 proofs.
* @fqlx: full EC1 absorption, repairs and exact interfaces for EC2/EC3,
  finite matching and Tutte arguments, saturation/completion, quantitative
  finite stability, host transfer, parameters and whole-theorem assembly.

The original R1 definitions and its proved lower construction are inlined.
No unproved reduction hypothesis is imported or assumed by OMA.solution.
Former modules are section-wrapped to retain their open-name scopes.
-/
''']

for index, (name, path, source) in enumerate(ordered):
    lines = []
    for line in source.splitlines():
        if re.match(r'^import\s', line):
            continue
        if re.match(r'^\s*#print\b', line):
            continue
        if re.match(r'^\s*set_option\s+backward\.', line):
            raise RuntimeError(f'Forbidden elaboration option in {name}: {line}')
        line = re.sub(r'([<>≤≥≠])(?=\w)', r'\1 ', line)
        lines.append(line)
    parts.append(f'\n/- Source module: {name}.lean -/\nsection WholeModule{index}\n'
                 + '\n'.join(lines).strip() + f'\n\nend WholeModule{index}\n')

source = '\n'.join(parts) + '\n'
dest = repo / 'proofs' / (target + '.lean')
dest.write_text(source)
(root / 'WholeCombined.lean').write_text(source)
manifest = {
    'target': target,
    'status': 'Assembled source; exact reference check required before a full proof is claimed.',
    'modules': [{'name': n, 'path': str(p), 'sha256': hashlib.sha256(s.encode()).hexdigest()}
                for n, p, s in ordered],
    'external_imports': headers,
    'lines': len(source.splitlines()),
    'bytes': len(source.encode()),
    'sha256': hashlib.sha256(source.encode()).hexdigest(),
}
(root / 'whole_assembly_manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
print(json.dumps({k: v for k, v in manifest.items() if k != 'modules'}, indent=2))
print('Local modules:', len(ordered))

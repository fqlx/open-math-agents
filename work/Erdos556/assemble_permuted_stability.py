from pathlib import Path
import hashlib,json,re
base=Path('/workspace/scratch/9eb232292519')
modules={m['name']:Path(m['path']) for m in json.loads((base/'whole_assembly_manifest.json').read_text())['modules']}
modules['PermutedHostStability']=base/'PermutedHostStability.lean'
seen=set();ordered=[];external=set()
def visit(n):
    if n in seen:return
    p=modules.get(n)
    if p is None:
        if n.startswith('Mathlib'):external.add(n)
        return
    seen.add(n)
    for i in re.findall(r'^import\s+(\S+)',p.read_text(),flags=re.M):visit(i)
    ordered.append((n,p))
visit('PermutedHostStability')
header='''/-!
Erdős Problem 556: colour-permuted host stability, proved independently of
all three extremal absorption theorems. Credit: @fqlx.

Mathematical sources:
* F. S. Benevides and J. Skokan, The 3-colored Ramsey number of even cycles,
  Journal of Combinatorial Theory, Series B 99 (2009), 690–708.
* S. Letzter, An improvement on Łuczak's connected matchings method.

Code provenance (the original notices are retained below):
* @green-notes, accepted PR3417: connected-matching cycle embedding.
* @bmander, PR13771: simultaneous regularity and density lifting; underlying
  Mathlib regularity work by Yaël Dillies and Bhavik Mehta, Apache-2.0.
* @senamakel: original extremal conventions and exact interface.
* @fqlx: finite matching classification, Tutte and saturation arguments,
  completion, quantitative stability, host transfer and this interface.

The proof uses common regularity, connected-matching cycle embedding,
finite stability, and explicit transfer of block sizes and densities.
Every local source module is section-wrapped to preserve its open scopes.
-/
'''
first='OMAReductions.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R3'
chunks=[f'import {first}\n',*(f'import {n}\n' for n in sorted(external)),'\n',header]
manifest=[]
for index,(name,path) in enumerate(ordered):
    source=path.read_text()
    body=''.join(line for line in source.splitlines(True) if not re.match(r'^(?:import\s|#print\s)',line))
    assert not re.search(r'set_option\s+backward\.',body),(name,'forbidden option')
    body=re.sub(r'([<>≤≥≠])(?=\w)',r'\1 ',body)
    chunks.append(f'\n/- Source module: {name}.lean -/\nsection PermutedModule{index}\n{body}\nend PermutedModule{index}\n')
    manifest.append({'name':name,'path':str(path),'source_sha256':hashlib.sha256(source.encode()).hexdigest(),'source_bytes':len(source.encode()),'inlined_body_bytes':len(body.encode())})
chunks.append('''\ntheorem OMA.solution :
    OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R3.H4 := by
  change MatchingStability.PermutedHostStability
  exact MatchingStability.permuted_host_stability
''')
out=''.join(chunks);dst=base/'PermutedStabilityCombined.lean';dst.write_text(out)
report={'target':'Erdos556.erdos_556.variants.benevides_skokan_large_even.R3.H4','first_import':first,'output':str(dst),'bytes':len(out.encode()),'lines':out.count('\n'),'sha256':hashlib.sha256(out.encode()).hexdigest(),'modules':manifest,'external_imports':sorted(external),'status':'Assembled from checked source modules; requires revised R3 interface and final compilation/reference gate.'}
(base/'permuted_stability_assembly_manifest.json').write_text(json.dumps(report,indent=2))
print({k:report[k] for k in ['bytes','lines','sha256']});print('module_count',len(manifest),'cap_margin',512*1024-len(out.encode()))

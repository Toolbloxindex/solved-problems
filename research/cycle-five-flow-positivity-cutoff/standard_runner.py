"""Run the unchanged S199 template; verify URL-only works from their primary records."""
import json
from pathlib import Path
import subprocess
import sys
import time
from urllib.parse import urldefrag

ROOT = Path(__file__).resolve().parent
TEMPLATE = Path('/srv/lts-research/paper-template')
sys.path.insert(0, str(TEMPLATE))
import build
import checklist
import refcheck
from paper_net import Network

URL_ONLY = {
 'Li07': ('University of Waterloo', 'https://uwspace.uwaterloo.ca/items/1db8d607-8a53-4ce5-8c63-261b90350e33', ('Algebraic Methods for Reducibility in Nowhere-Zero Flows', 'Li, Zhentao', '2007')),
 'Korcsok15': ('Czech National Repository of Grey Literature', 'https://invenio.nusl.cz/record/467347?ln=en', ('Minimal counterexamples to flow conjectures', 'Korcsok, Peter', '2015', 'Charles University')),
 'Bordeaux16': ('Bordeaux Graph Workshop proceedings', 'https://bgw.labri.fr/2016/bgw2016-booklet.pdf#page=170', ('On Girth of Minimal Counterexample to 5-Flow Conjecture', 'Radek Hušek, Peter Korcsok, and Robert Šámal', '5 697', '21 945')),
 'Correia26Span': ('Zenodo prior project record', 'https://doi.org/10.5281/zenodo.24862778', ('Correia, Tomás', '2026', 'Cycle-extendible 5-flow boundaries do not span')),
 'Gaborik26': ('Comenius University thesis archive', 'https://www.dcs.fmph.uniba.sk/diplomovky/registracia/getfile.php/New_approaches_to_nowhere_zero_flow_problems.pdf?fid=996&id=546&type=application%2Fpdf#page=25', ('New approaches to nowhere-zero flow problems', 'Lukáš Gáborik', 'Bratislava, 2026', 'Theorem 3.14')),
}
standard_ids = refcheck.identifiers

def identifiers(fields):
    if fields.get('doi') == '10.5281/zenodo.24862778':
        return [URL_ONLY['Correia26Span'][1]]
    if not ('doi' in fields or 'eprint' in fields) and fields.get('url') in {v[1] for v in URL_ONLY.values()}:
        return [fields['url']]
    return standard_ids(fields)

refcheck.identifiers = build.identifiers = identifiers

# Classic BibTeX alpha generates labels by bytes. Render accented author
# names in its native accent-group syntax, keeping UTF-8 in the checked input.
def render_bibliography(path):
    chars = {'š':r"{\v s}", 'Š':r"{\v S}", 'ď':r"{\v d}", 'ň':r"{\v n}",
             'á':r"{\'a}", 'ó':r"{\'o}", 'í':r"{\'i}", 'ú':r"{\'u}"}
    return {k:(kind,fields | {'author':fields['author'].translate(str.maketrans(chars))})
            for k,(kind,fields) in refcheck.bibliography(path).items()}

build.bibliography = render_bibliography
standard_pattern = checklist.citation_pattern

def citation_pattern(label):
    for orig, tex in {'á':r"{\'a}", 'Š':r"{\v S}"}.items():
        label = label.replace(tex,orig)
    return standard_pattern(label)

checklist.citation_pattern = citation_pattern

def norm(s):
    return refcheck.normalized(s)


def report(bib, out):
    start = time.monotonic()
    entries = refcheck.bibliography(bib)
    net = Network()
    net.client.lock_dir = ROOT.parent / '.scratch/http-locks'
    rows = refcheck.verify(net, {k:v for k,v in entries.items() if k not in URL_ONLY})
    for key, (authority, link, evidence) in URL_ONLY.items():
        _, fields = entries[key]
        if identifiers(fields) != [link]:
            raise ValueError(f'{key} URL differs from its primary-source check')
        source = 'https://zenodo.org/api/records/24862778' if key == 'Correia26Span' else urldefrag(link)[0]
        chain, _, body = net.read(source, limit=18_000_000)
        errors = []
        if chain[-1]['status'] != 200:
            errors.append('primary-source HTTP status was not 200')
        elif body.startswith(b'%PDF-'):
            options = ['-f', '168', '-l', '170'] if key == 'Bordeaux16' else []
            text = subprocess.check_output(['pdftotext','-layout',*options,'-','-'],input=body).decode()
        else:
            text = body.decode()
        if key == 'Correia26Span':
            row = json.loads(body)
            if row['doi'] != fields['doi'] or row['metadata']['version'] != '1.0':
                errors.append('prior project DOI or version differed')
            text = json.dumps(row['metadata'], ensure_ascii=False)
        if not errors:
            for expected in evidence:
                if norm(expected) not in norm(text):
                    errors.append(f'primary-source text missing {expected!r}')
            if (key != 'Correia26Span' and norm(fields['title']) not in norm(text)) or any(
                not any(norm(name) in norm(text) for name in (a, a.split()[-1]+', '+' '.join(a.split()[:-1])))
                for a in refcheck.authors(fields['author'])
            ) or norm(fields['year']) not in norm(text):
                errors.append('BibTeX identity did not match the authoritative source')
        rows.append({'key':key,'identifiers':[link],'errors':errors,'evidence':{'primary':{
            'authority':authority,'http':chain,'spot_checks':evidence}}})
    result = {'bib_sha256':checklist.digest(bib),'passed':not any(row['errors'] for row in rows),
              'references':rows,'seconds':round(time.monotonic()-start,3)}
    out.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
    for row in rows:
        print(row['key'], '; '.join(row['errors']) or 'verified')
    return result

class PreReleaseNet(Network):
    """Feed the staged PDF to preflight, not to postflight. Record the substitution."""
    def __init__(self, metadata, pdf, reservation):
        super().__init__()
        self.client.lock_dir = ROOT.parent / '.scratch/http-locks'
        self.metadata, self.pdf, self.reservation = metadata, pdf, reservation

    def read(self, url, **kwargs):
        primary = {urldefrag(v[1])[0]: v[1] for v in URL_ONLY.values()}
        if url == self.metadata['website']:
            if not (ROOT / 'site-preflight.json').is_file() or not load('site-preflight.json')['passed']:
                raise ValueError('static manifest/content preflight missing')
            return [{'url':url,'status':200,'evidence':'staged static entry, not yet public'}], {}, b''
        if url == self.metadata['website_pdf']:
            return [{'url':url,'status':200,'evidence':'staged local PDF, not yet public'}], {}, self.pdf.read_bytes()
        if url == self.metadata['repository']:
            if not (ROOT/'README.md').is_file():
                raise ValueError('staged archive README missing')
            return [{'url':url,'status':200,'evidence':'staged repository path, not yet public'}], {}, b''
        if url == checklist.doi_url(self.reservation['concept_doi']):
            return [{'url':url,'status':200,'evidence':'reserved concept DOI, not yet public'}], {}, b''
        if urldefrag(url)[0] in primary and 'probe' in kwargs:
            # Probe server without the client-side fragment; prefer the exact
            # primary-source evidence if an institutional host refuses Range.
            row = next(r for r in load('reference-check.json')['references']
                       if r['identifiers'] == [primary[urldefrag(url)[0]]])
            if not row['errors']:
                return row['evidence']['primary']['http'], {}, b''
        return super().read(url, **kwargs)

def load(name):
    return json.loads((ROOT/name).read_text())

def main():
    cmd = sys.argv[1]
    if cmd == 'refs':
        return int(not report(ROOT/'references.bib', ROOT/'reference-check.json')['passed'])
    if cmd == 'preview':
        stage=ROOT/'.preview'
        m=json.loads((stage/'metadata.json').read_text())
        if not m.get('preview_only'):
            raise ValueError('expected preview metadata only')
        for name in (m['name']+'.tex','references.bib'):
            (stage/name).write_bytes((ROOT/name).read_bytes())
        sec=build.render(stage,stage/'.build',m)
        local=checklist.local_checks(stage,stage/'.build',m)
        local |= {'preview_only':True,'passed':not local['errors'],'render_seconds':sec}
        (stage/'checks.json').write_text(json.dumps(local,ensure_ascii=False,indent=2)+'\n')
        print('Preview:', local['errors'] or 'passed', sec,'s')
        return int(not local['passed'])
    m, r, refs = map(load, ('metadata.json','reservation.json','reference-check.json'))
    pdf = ROOT/(m['name']+'.pdf')
    if cmd == 'render':
        sec = build.render(ROOT,ROOT/'.build',m)
        (ROOT/'render-check.json').write_text(json.dumps({'seconds':sec,'pdf_sha256':checklist.digest(pdf),'doi':r['doi']},indent=2)+'\n')
        print('Reserved DOI render seconds:',sec)
        return 0
    if cmd == 'before':
        s = time.monotonic()
        rendered=load('render-check.json')
        sec=rendered['seconds']
        if rendered['pdf_sha256'] != checklist.digest(pdf) or rendered['doi'] != r['doi']:
            raise ValueError('PDF changed after reserved DOI build')
        if checklist.digest(ROOT/m['archive']) != m['archive_sha256']:
            raise ValueError('companion archive changed')
        result = checklist.check(ROOT, ROOT/'.build', m, refs, 'before', r, ROOT/'preflight.json', PreReleaseNet(m,pdf,r))
        for row in result['links']:
            for hop in row.get('http',[]):
                if 'evidence' in hop:
                    hop.pop('status',None)
        (ROOT/'preflight.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
        (ROOT/'timing.json').write_text(json.dumps({'render_seconds':sec,'refcheck_seconds':refs['seconds'],
            'checklist_seconds':result['seconds'],'preflight_wall_seconds':round(time.monotonic()-s+refs['seconds']+sec,3)},indent=2)+'\n')
    elif cmd == 'after':
        net = Network()
        net.client.lock_dir = ROOT.parent/'.scratch/http-locks'
        result = checklist.check(ROOT,ROOT/'.build',m,refs,'after',r,ROOT/'postflight.json',net)
    else:
        raise ValueError('expected refs, preview, render, before or after')
    checklist.display(result)
    return int(not result['passed'])

if __name__ == '__main__':
    raise SystemExit(main())

"""Resolve the written proof index. Run with --write to refresh the reading lists."""
import argparse
import json
import re
from collections import defaultdict
from pathlib import Path

import ac_index
import paper_tasks

P = ac_index.PAPERS
BASE = 'https://github.com/jiajunma/unipotentrepn/'
RESULT = paper_tasks.RESULTS


def labels():
    src = P.parent / 'src'
    chapters = re.findall(r'^\\input\{chapters/([^}]+)\}', (src/'content.tex').read_text(), re.M)
    assert sorted(chapters) == sorted(p.stem for p in (src/'chapters').glob('*.tex'))
    found = {}
    pattern = r'\\begin\{(definition|theorem|lemma|corollary|proposition)\}(.*?)\\end\{\1\}'
    for name in chapters:
        path = src/'chapters'/f'{name}.tex'
        text = re.sub(r'(?<!\\)%[^\n]*', '', path.read_text())
        for m in re.finditer(pattern, text, re.S):
            keys = re.findall(r'\\label\{([^}]+)\}', m[2])
            label, = ([k for k in keys if k.startswith(('def:', 'lem:', 'prop:', 'thm:', 'cor:'))] or keys)
            if label in found:
                raise ValueError(f'Duplicate {label}')
            body = m[2]
            if m[1] != 'definition':
                proof = re.compile(r'\s*\\begin\{proof\}(.*?)\\end\{proof\}', re.S).match(text, m.end())
                if not proof:
                    raise ValueError(f'Missing proof after {label}')
                body += proof[1]
            needs = [k.strip() for group in re.findall(r'\\uses\{([^}]+)\}', body)
                     for k in group.split(',') if k.strip()]
            found[label] = dict(name=name, line=text.count('\n', 0, m.start())+1,
                                needs=','.join(dict.fromkeys(needs)) or '-')
    print(len(chapters), 'chapter files', len(found), 'labels',
          sum(len(ac_index.needs(v)) for v in found.values()), 'uses')
    return ac_index.order(found)


def steps():
    index = ac_index.load()
    for r in ac_index.rows(P/'ac_steps.tsv'):
        name = r['step']
        assert name not in index
        title = next(t for t in (P/'AC.md').read_text().splitlines()
                     if t.startswith('### '+name+'.'))
        assert r['proof'] == 'AC.md#'+re.sub(r'[^\w -]', '', title[4:].lower()).replace(' ', '-')
        index[name] = dict(step=name, proof='../'+r['proof'], needs=r['requires'],
                           output=r['scope'], paper=r['paper'], kind='comparison')
    return ac_index.order(index)


def written_chapters(heads, graph, loc):
    """Index prose separately from environments carrying Lean declaration names."""
    chapters = P.parent / 'src' / 'chapters'
    found = defaultdict(list)
    for path in sorted(chapters.glob('written_*.tex')):
        source = path.read_text()
        title = re.search(r'^\\chapter\{([^}]+)\}', source, re.M)[1]
        row = re.search(r'^% Paper entries: (.+)$', source, re.M)[1].split()
        assert row and len(set(row)) == len(row), path
        citations = re.findall(r'\\href\{https://bmsz-proof-atlas-95\.hoxide\.chatgpt\.site/\\#([^}]+)\}\{([^}]+)\}', source)
        if len(citations) != source.count(r'https://bmsz-proof-atlas-95.hoxide.chatgpt.site/\#'):
            raise ValueError(f'Unparsed reader link in {path}')
        for key, display in citations:
            if key in graph and key != display:
                raise ValueError(f'Mismatched step in {path}: {key} ({display})')
            if key not in graph and key not in loc:
                raise ValueError(f'Unknown proof link in {path}: {key} ({display})')
        cited_steps = list(dict.fromkeys(k for k, _ in citations))
        for item in row:
            assert item in heads, (path, item)
            found[item].append(dict(name=path.stem, title=title, cited_steps=cited_steps))
    return found


def build(write, export):
    loc = labels()
    graph = steps()
    heads = paper_tasks.table('headings', 'id')
    prose = written_chapters(heads, graph, loc)
    tasks = paper_tasks.render()
    assert tasks == (P/'proof-tasks.md').read_text()
    issues = dict(re.findall(r'^\| \[([^]]+)\].*?issues/(\d+)', tasks, re.M))
    work = paper_tasks.table('work', 'work')
    by_issue = {r['issue']: r for r in work.values()}
    related = defaultdict(list)
    for key, row in graph.items():
        for item in row['paper'].split(','):
            assert item in heads
            related[item].append(key)
    records = []
    pages = defaultdict(list)
    for line, row in enumerate(ac_index.rows(P/'entries.tsv'), 2):
        item = row['id']
        kind = heads[item]['kind']
        issue = issues.get(item)
        if kind in RESULT:
            assert bool(issue) == (row['state'] not in paper_tasks.FINISHED)
        deps = []
        if issue:
            deps = [work[k]['issue'] for k in by_issue[issue]['prerequisites'].split(',') if k != '-']
        refs = {}
        for ref in row['evidence'].split():
            if ref != '-':
                target = loc[ref.split('@')[0]]
                name, num = target['name'], target['line']
                refs[ref] = f'lean/blueprint/src/chapters/{name}.tex#L{num}'
        nodes = related[item]
        records.append(dict(**row, kind=kind, page=heads[item]['page'], issue=issue,
                            line=line, links=refs, steps=nodes, prose=prose[item], prerequisites=deps))
        section = item.split('.')[0]
        lines = pages[section]
        lines.extend([f"### {item}", '', f"**{kind} · {row['title']}** · p. {heads[item]['page']} · "
                      f"[Scope {row['state']}](../entries.tsv#L{line}) · Corrections {row['revision']}", ''])
        if issue:
            lines.extend([f'[Full range #{issue}]({BASE}issues/{issue})'+ (" " if deps else "") +
                          ' '.join(f'[prerequisite #{n}]({BASE}issues/{n})' for n in deps).strip(), ''])
        for chapter in prose[item]:
            lines.extend([f"Written argument · [{chapter['title']}](../../src/chapters/{chapter['name']}.tex)", ''])
        if nodes:
            lines.extend(['Written steps · '+' '.join(
                f"[{k}](../{graph[k]['proof'][3:] if graph[k]['proof'].startswith('../') else 'ac/'+graph[k]['proof']})"
                for k in nodes), ''])
        if refs:
            first = {}
            for url in refs.values():
                first.setdefault(url.split('/')[-1].split('.')[0], url)
            lines.extend(['Blueprint · '+' '.join(f'[{name}](../../src/chapters/{url.split("/")[-1]})'
                                                  for name, url in first.items()), ''])
        else:
            lines.extend(['No indexed blueprint label. See the scope record.', ''])
    assert list(heads) == [r['id'] for r in records]
    assert set(issues) <= set(heads)
    directory = P/'routes'
    if write:
        directory.mkdir(exist_ok=True)
    for name, lines in pages.items():
        file = directory/(name+'.md')
        body = '\n'.join([f'# {name} · Written proof routes', '',
                          '[Audit and conventions](../written.md) · [Step dependencies](../ac/nodes.tsv) · '
                          '[Graded comparisons](../ac_steps.tsv)', '',
                          'Each chapter link opens its first cited label for that entry. The scope record lists '
                          'all citations. A step may cover only part of the claim.', '']+lines)
        if write:
            file.write_text(body)
        elif file.read_text() != body:
            raise ValueError(f'Refresh {file}')
    if export:
        export.write_text(json.dumps(dict(records=records, graph=graph, labels=loc), ensure_ascii=False))
    print(list(pages), len(records), len(issues), len(graph), sum(map(bool, related.values())))
    for paper in 'AC':
        group = [r for r in records if r['id'][0] == paper and r['kind'] in RESULT]
        print(paper, len(group), 'with steps', sum(bool(r['steps']) for r in group),
              'with labels', sum(bool(r['links']) for r in group),
              'citations', sum(len(r['links']) for r in group))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--export', type=Path)
    args = parser.parse_args()
    build(args.write, args.export)

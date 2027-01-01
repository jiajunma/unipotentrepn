"""Connect reviewed SHEAF statements, written proofs and actual Lean declarations."""
from __future__ import annotations

from collections import defaultdict
from copy import deepcopy
import re

import descriptions
import graph
import passages
import spans
import targets
from records import DATA, NODE, ROOT, order, read, require, rows, sha, unique


def distinct(items):
    return list(dict.fromkeys(items))


def identity(name):
    """Keep readable names when possible. Never drop a suffix to meet the SHEAF limit."""
    key = "Lean." + name
    if NODE.fullmatch(key):
        return key
    short = re.sub("[^A-Za-z0-9._-]", "_", name.rsplit(".", 1)[-1])[:64]
    return f"Lean.{short}.{sha(name.encode())[:24]}"


def expand(labels, refs):
    """Respect the exact selectors of the concordance, even inside grouped proofs."""
    selected = []
    for ref in refs:
        k = ref.partition("@")[0]
        require(k in labels, f"Unknown blueprint label {k}")
        selected.extend(passages.select(labels[k], ref))
    return distinct(selected)


def by_name(labels):
    """The earliest occurrence is acyclic. Preserve all additional passages for the reader."""
    keys = order({k: d["stmt_deps"] + d["proof_deps"] for k, d in labels.items()})
    result = defaultdict(list)
    for k in keys:
        for n in labels[k]["declarations"]:
            result[n].append(k)
    return dict(result)


def statement(code, kind):
    """Use a verbatim source header where the proof starts with a tactic block.

    Keep the whole command for term style or generated declarations. The code field
    always carries the complete Lean range. Surrounding variables and instances are
    interpreted in the original module.
    """
    if kind == "theorem":
        m = re.search(r":=\s*by\b", code)
        if code.count(":=") == 1:
            return code.partition(":=")[0].rstrip()
        if m and ":=" not in code[:m.start()] and code[:m.start()].strip():
            return code[:m.start()].rstrip()
    return code


class Catalog:
    def __init__(self):
        self.labels = passages.blueprint()
        self.groups = by_name(self.labels)
        self.commands, self.external = spans.load()
        self.bindings = {n: d for n, d in self.commands.items() if n in self.groups and d.batch}
        self.paper = targets.register()
        self.notes = descriptions.load(self.commands, self.groups)
        self.ids = {n: identity(n) for n in (*self.groups, *self.notes)}
        self.roots = {}
        for row in rows(DATA / "dag/targets.tsv"):
            names = expand(self.labels, [row["selector"]])
            require(len(names) == 1 and names[0] not in self.roots and NODE.fullmatch(row["id"]),
                    f"Invalid key target {row}")
            n = names[0]
            require(n in self.bindings and self.bindings[n].kind == "theorem",
                    f"Choose a theorem for {row['id']}")
            self.ids[n] = row["id"]
            self.roots[n] = row
        require(len(set(self.ids.values())) == len(self.ids), "Colliding SHEAF declaration IDs")
        require(not self.bindings.keys() & self.external.keys() and
                self.groups.keys() == self.bindings.keys() | self.external.keys(),
                "The named declarations have changed since the Lean range export")
        self.papers = {k: expand(self.labels, row["references"]) for k, row in self.paper.items()}

    def ids_for(self, refs):
        return [self.ids[n] for n in expand(self.labels, refs)]

    def declarations(self):
        """Expand shared passages once per declaration without conflating the group with a theorem."""
        groups, nodes = {}, {}
        for k, p in self.labels.items():
            groups[k] = (self.ids_for(p["stmt_deps"]), self.ids_for(p["proof_deps"]))
        last = None
        for n, b in self.bindings.items():
            if last != b.module:
                text = spans.read_module(b.path())
                last = b.module
            command = b.extract(text)
            key = self.ids[n]
            ks = self.groups[n]
            k = ks[0]
            label = self.labels[k]
            sd, pd = groups[k]
            theorem = b.kind == "theorem"
            source = label["source"]
            written = label["written_proof"]
            meta = dict(mode="reuse", issue=822, sources=distinct(
                [self.labels[a]["source"] for a in ks] + [b.link()]), corrections=[],
                scope=f"Declaration {n} in the group {k}. Keep all parameters of the Lean command.",
                hypotheses=[], evidence=b.batch, labels=ks,
                review="Use the original module with its variables, instances and hypotheses. "
                       "The written argument covers the group. This binding identifies one member.")
            d = dict(id=key, kind="statement" if theorem else "definition", source=source,
                     statement=label["statement"], stmt_deps=sd, proof_deps=[],
                     lean=dict(module=b.module, declaration=n, statement=statement(command, b.kind),
                               code=command, kind=b.kind, span=b.span),
                     bmsz=meta)
            if theorem and written:
                d.update(proof_origin=source, proof_deps=pd,
                         proof=[dict(text=written, uses=pd, elementary=not pd)])
            if n in self.roots:
                row = self.roots[n]
                d["target"] = True
                meta.update(issue=int(row["issue"]), route=row["selector"])
            nodes[key] = d
        pin = graph.pin()
        for n, row in self.external.items():
            p = self.labels[self.groups[n][0]]
            source = p["source"]
            require(f"/{pin}/" in row["url"] and p["kind"] == "definition",
                    f"Recheck Mathlib specialization {n}")
            key = self.ids[n]
            nodes[key] = dict(id=key, kind="definition", source=source,
                statement=p["statement"], stmt_deps=[], proof_deps=[],
                bmsz=dict(mode="mathlib", issue=822, scope=row["url"], sources=[source],
                          corrections=[], hypotheses=[], labels=self.groups[n]),
                mathlib_searches=dict(tool="Lean Reader", revision=pin, date="2027-01-01",
                                      result=[dict(query=n, result=row["url"])]),
                mathlib_match=dict(declaration=n, comparison="Reader resolves this exact name in "
                                   "Mathlib on YoungDiagram at the pinned revision."))
        nodes.update(descriptions.declarations(self.notes, self.commands, self.ids, statement))
        return nodes

    def route(self, refs, level, review):
        require(level in {"complete", "component", "reference"} and graph.text(review),
                "Missing coverage or scope review")
        require(graph.texts(refs) and refs, "Empty or duplicate evidence selector")
        return dict(level=level, references=refs, nodes=self.ids_for(refs), review=review)

    def key_records(self, declarations):
        return {self.ids[n]: declarations[self.ids[n]] for n in self.roots}

    def connect(self, nodes):
        """Add declaration nodes and evidence routes. Keep the original written proof intact."""
        declarations = self.declarations()
        for i, record in self.key_records(declarations).items():
            require(nodes.pop(i, None) == record, f"Missing or stale key target {i}")
        require(not nodes.keys() & declarations.keys(), "SHEAF name collides with a declaration")
        nodes.update(declarations)
        connect_arguments(nodes, self.paper, arguments())
        for key, row in self.paper.items():
            if key not in nodes:
                nodes[key] = paper_target(row)
            d = nodes[key]
            require("formal" not in d, f"Conflicting paper routes for {key}")
            if not row["references"]:
                continue
            level = "complete" if row["state"] in {"P", "E", "D"} else (
                "reference" if row["state"] == "R" else "component")
            formal = self.route(row["references"], level, row["scope"])
            if level == "complete" and d["kind"] == "statement":
                require(any(declarations[i]["kind"] == "statement" for i in formal["nodes"]),
                        f"No theorem for {key}")
            d["formal"] = formal
            if level == "complete" and d["bmsz"]["mode"] == "seed":
                d["bmsz"]["mode"] = "route"
        for k, r in links().items():
            require(k in nodes and "formal" not in nodes[k], f"Invalid route owner {k}")
            refs = [] if r["references"] == "-" else r["references"].split()
            for item in r["papers"].split():
                if item == "-":
                    continue
                p = self.paper[item]
                if r["level"] == "complete":
                    require(p["state"] in {"P", "E", "D"}, f"{item} is still open")
                refs.extend(p["references"])
            review = r["review"]
            if review == "@scope":
                review = "\n".join(f"{name} ({self.paper[name]['status']}). {self.paper[name]['scope']}"
                                   for name in r["papers"].split())
            nodes[k]["formal"] = self.route(distinct(refs), r["level"], review)
        return nodes


def arguments():
    path = DATA / "dag/arguments.tsv"
    return unique(((r["paper"], r) for r in rows(path)), "numbered written argument")


def connect_arguments(nodes, paper, reviewed):
    """Materialize the same text under the paper ID before joining any Lean evidence."""
    for key, match in reviewed.items():
        name = match["node"]
        require(key in paper and key not in nodes and name in nodes and name not in paper,
                f"Unknown or conflicting written argument {key} / {name}")
        row, d = paper[key], nodes[name]
        require(row["kind"] not in {"Definition", "Hypothesis"} and d["kind"] == "statement"
                and d["bmsz"]["mode"] == "split" and d.get("proof") and
                graph.claim_digest(d) == match["claim_sha256"] and graph.text(match["review"]),
                f"Review the statement of {key} against {name}")
        info = dict(owner=name, review=match["review"],
                    sources=["sheaf/dag/arguments.tsv", row["concordance"], row["route"]])
        nodes[key] = dict(deepcopy(d), id=key, target=True, argument=info)


def links():
    return unique(((r["node"], r) for r in rows(DATA / "dag/routes.tsv")), "reviewed route")


def paper_target(row):
    """Retain the status of a numbered target independently of its Lean constituents."""
    key = row["id"]
    stmt = row["kind"] not in {"Definition", "Hypothesis"}
    return dict(id=key, kind="statement" if stmt else "definition", target=stmt,
        source=row["source"], statement=row["title"] + "\n" + row["scope"],
        stmt_deps=[], proof_deps=[], bmsz=dict(mode="seed", issue=row["parent"] or
        (820 if key.startswith("A-") else 821), hypotheses=row["inputs"], sources=[
            row["concordance"], row["route"]], corrections=["lean/blueprint/papers/README.md"],
        scope=row["status"] + ". " + row["scope"]))

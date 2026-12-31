"""Track scoped mathematical inputs independently of the migration's proof status."""
from __future__ import annotations

from collections import Counter
import re

from records import DATA, ROOT, require, rows, split, unique
import targets

INDEX = DATA / "migration/inputs.tsv"
DOMAIN = ROOT / "lean/CombUnipotent/LocalData.lean"
RETIRED = "BMSZ.LocalAssumptions"


def register():
    work = targets.issues()
    result = unique(((row["former_field"], row) for row in rows(INDEX)), "former field")
    for field, item in result.items():
        status, names = item["disposition"], split(item["current"])
        tasks = split(item["work"])
        require(status in {"specialized", "unused", "conditional"}, f"Disposition of {field}")
        require(bool(item["application"].strip()), f"Missing application of {field}")
        require(len(set(tasks)) == len(tasks) and all(k in work for k in tasks),
                f"Missing or repeated issue for {field}")
        require(len(set(names)) == len(names), f"Repeated target for {field}")
        if status == "unused":
            require(not names and not tasks, f"Unused field {field} has a replacement")
        else:
            require(names and tasks, f"Missing declaration or proof issue for {field}")
        item["names"] = names
        item["issues"] = [work[k]["issue"] for k in tasks]
    return result


def check_domains(index, source):
    """Check the inventory of individual propositions in the source."""
    selectors = source.split("structure LocalData where", 1)[1].split("namespace LocalData", 1)[0]
    require(not re.search(r"(?m)^  (?:siegel|enveloping|groups) :", selectors),
            "Obsolete registry in LocalData")
    domains = set(re.findall(r"(?m)^abbrev (\w+On) \(D : LocalData\) : Prop :=", source))
    expected = []
    for field, row in index.items():
        if row["disposition"] == "conditional":
            predicate = field[:1].upper() + field[1:] + "On"
            require(row["names"] == ["BMSZ.LocalData." + predicate],
                    f"Wrong domain map for {field}")
            expected.append(predicate)
    require(len(expected) == len(set(expected)) and set(expected) == domains,
            f"Review the domain map: {sorted(set(expected) ^ domains)}")


def check_library(index, declarations):
    """Consume the *entire* exported environment, including generated declarations."""
    required = unique(((n, "definition" if r["disposition"] == "conditional" else "theorem")
                       for r in index.values() for n in r["names"]), "mapped input")
    for decl in declarations:
        name = decl["name"]
        for n in (name, *decl["type"], *decl["value"]):
            require(n != RETIRED and not n.startswith(RETIRED + "."),
                    f"Retired dependency at {name}: {n}")
        if name in required:
            require(decl["kind"] == required.pop(name), f"Unexpected kind of {name}")
    require(not required, f"Missing mathematical inputs: {sorted(required)}")


if __name__ == "__main__":
    import argparse
    from pathlib import Path
    from records import lines

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory", type=Path, help="Raw Inventory.lean output on a private path")
    args = parser.parse_args()
    index = register()
    check_domains(index, DOMAIN.read_text(encoding="utf-8"))
    if args.inventory:
        check_library(index, lines(args.inventory))
    print(dict(sorted(Counter(r["disposition"] for r in index.values()).items())))

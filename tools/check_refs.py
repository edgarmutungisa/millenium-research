"""Check that cited papers exist, using the arXiv API and Crossref.

Author: Mutungisa Edgar

Usage:
  python tools/check_refs.py arxiv 1803.01950 2204.12737 ...
  python tools/check_refs.py crossref "Wilson Confinement of quarks 1974" ...

Prints title, authors, year and journal reference for each item, so a human can
confirm it matches the citation. It never fills gaps: a failed lookup is reported as FAILED.
"""
import json
import sys
import time
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET

UA = {"User-Agent": "reference-checker/0.1 (research workspace)"}
NS = {"a": "http://www.w3.org/2005/Atom", "x": "http://arxiv.org/schemas/atom"}


def get(url):
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=60) as r:
        return r.read()


def arxiv(ids):
    url = "https://export.arxiv.org/api/query?max_results=100&id_list=" + ",".join(ids)
    root = ET.fromstring(get(url))
    for e in root.findall("a:entry", NS):
        aid = e.findtext("a:id", "", NS).rsplit("/abs/", 1)[-1]
        title = " ".join(e.findtext("a:title", "", NS).split())
        authors = ", ".join(a.findtext("a:name", "", NS) for a in e.findall("a:author", NS))
        year = e.findtext("a:published", "", NS)[:10]
        jref = e.findtext("x:journal_ref", "", NS)
        doi = e.findtext("x:doi", "", NS)
        abstract = " ".join(e.findtext("a:summary", "", NS).split())
        print(f"[arXiv:{aid}] {title}\n  authors: {authors}\n  first posted: {year}"
              f"\n  journal: {jref or '-'} doi: {doi or '-'}\n  abstract: {abstract[:400]}\n")


def crossref(query):
    url = ("https://api.crossref.org/works?rows=1&query.bibliographic="
           + urllib.parse.quote(query))
    items = json.loads(get(url))["message"]["items"]
    if not items:
        print(f"[crossref] FAILED: {query}\n")
        return
    w = items[0]
    authors = ", ".join(f"{a.get('given', '')} {a.get('family', '')}".strip()
                        for a in w.get("author", []))
    year = (w.get("issued", {}).get("date-parts", [[None]])[0] or [None])[0]
    print(f"[crossref] query: {query}\n  title: {' '.join(w.get('title', ['-']))}"
          f"\n  authors: {authors}\n  journal: {' '.join(w.get('container-title', ['-']))}"
          f" vol {w.get('volume', '-')} pages {w.get('page', '-')} year {year}"
          f"\n  doi: {w.get('DOI', '-')}\n")


if __name__ == "__main__":
    mode, args = sys.argv[1], sys.argv[2:]
    if mode == "arxiv":
        arxiv(args)
    else:
        for q in args:
            try:
                crossref(q)
            except Exception as exc:  # report, never guess
                print(f"[crossref] FAILED ({exc}): {q}\n")
            time.sleep(1)

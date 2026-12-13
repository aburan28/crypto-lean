#!/usr/bin/env python3
"""Derive the companion module from the challenge sheet with the proofs inline.

    python3 tools/derive_companion.py <Machine.lean with proofs inline> <output Machine.lean>

The input is `lattices/Challenge/Machine.lean` of anthropics/formal-math at the
pinned commit with `challenge/inline-proofs.patch` applied. The output keeps the
license header, the imports, every proved statement (with its proof) and the
private helper lemmas, and drops every statement that is still `by sorry`
together with its doc comment and any `... in` line whose body it was. It also
replaces the module docstring. The result must contain no `sorry`.
"""
import re
import sys


def doc_end(src, k):
    j = k
    while not src[j].rstrip().endswith('-/'):
        j += 1
    return j


def sorry_end(src, k):
    """Index of the line that ends a `by sorry` statement starting at k, else None."""
    n = len(src)
    m = k
    while m < n and m <= k + 12:
        s = src[m]
        if m > k and (s.startswith('theorem ') or s.startswith('private theorem ') or
                      s.startswith('/--') or s.startswith('/-!') or s.startswith('end ') or
                      s.startswith('namespace ') or s.startswith('section') or s.startswith('@[')):
            return None
        if s.rstrip().endswith(':= by sorry') or s.strip() == 'sorry':
            return m
        m += 1
    return None


def derive(text):
    src = text.split('\n')
    n = len(src)
    out = []
    removed = []
    i = 0

    def drop_trailing_in():
        blanks = []
        while out and out[-1].strip() == '':
            blanks.append(out.pop())
        if out and re.match(r'^(variable|open|attribute)\b.*\bin$', out[-1]):
            out.pop()
        else:
            out.extend(reversed(blanks))
        while out and out[-1].strip() == '':
            out.pop()
        out.append('')

    while i < n:
        line = src[i]
        if line.startswith('/--'):
            k = doc_end(src, i) + 1
            while k < n and src[k].strip() == '':
                k += 1
            if k < n and src[k].startswith('theorem '):
                f = sorry_end(src, k)
                if f is not None:
                    removed.append(re.match(r'theorem\s+(\S+)', src[k]).group(1))
                    i = f + 1
                    drop_trailing_in()
                    continue
        elif line.startswith('theorem '):
            f = sorry_end(src, i)
            if f is not None:
                removed.append(re.match(r'theorem\s+(\S+)', line).group(1))
                i = f + 1
                drop_trailing_in()
                continue
        out.append(line)
        i += 1
    return '\n'.join(out), removed


OLD_DOC = ("/-! # The machine of `CryptoDefs/` against textbook notions\n\n"
           "The imported files hold definitions only: those of `CryptoDefs/` and `ConsistencyDefs/`. -/")

NEW_DOC = ("/-! # The proved statements of the `lattices` challenge sheet, as a companion module\n\n"
           "This file is derived from `Challenge/Machine.lean` of `anthropics/formal-math` (project `lattices`,\n"
           "commit `6bb031d7ecd6f25331359cd20e5d4333f389da9b`, Apache-2.0): it keeps the statements that were proved\n"
           "on 2026-12-04, under the same names, with their proofs, and the private helper lemmas those proofs use.\n"
           "The statements still unproved on the sheet are not restated here; in particular nothing in this file\n"
           "approaches `Machine.BQP ⊆ Machine.P`, which is an open problem.\n\n"
           "The imported files hold definitions only: those of `CryptoDefs/` and `ConsistencyDefs/`, plus Mathlib.\n"
           "Nothing is imported from the lattices `proof/` library, and the `Challenge` module itself, whose remaining\n"
           "statements are unproved, is not imported. -/")


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    text = open(sys.argv[1], encoding='utf-8').read()
    if text.count(OLD_DOC) != 1:
        sys.exit('unexpected input: the module docstring of the challenge sheet was not found exactly once')
    body, removed = derive(text)
    body = body.replace(OLD_DOC, NEW_DOC)
    bad = [line for line in body.split('\n') if 'sorry' in line or 'native_decide' in line]
    if bad or re.search(r'(?m)^axiom ', body):
        sys.exit('refusing to write: the result still contains ' + repr(bad[:3]))
    depth = 0
    for line in body.split('\n'):
        if re.match(r'^(namespace|section)\b', line):
            depth += 1
        elif re.match(r'^end\b', line):
            depth -= 1
        if depth < 0:
            sys.exit('refusing to write: unbalanced namespace/section structure')
    if depth != 0:
        sys.exit('refusing to write: unbalanced namespace/section structure')
    open(sys.argv[2], 'w', encoding='utf-8').write(body)
    kept = re.findall(r'(?m)^(?:_root_\.)?theorem\s+(\S+)', body)
    print(f'dropped {len(removed)} unproved statements; kept {len(kept)} proved statements',
          file=sys.stderr)


if __name__ == '__main__':
    main()

"""Count code lines and declared names in Agda files (the metric of
notes/sil-experiment.md): lines that are not blank, not comments and not
imports; names declared by type signatures, data and record declarations.

usage: python3 metrics.py FILE.agda ...       (paths relative to GTSFImp/)
       python3 metrics.py FILE.agda:N1,N2 ... (only the code lines of the
                                               declarations N1, N2, ...)"""
import os, re, sys

root = os.path.dirname(os.path.dirname(os.path.dirname(
    os.path.abspath(__file__))))
DATA = re.compile(r'^(  )?(data|record) (\S+)')
SIG = re.compile(r'^(  )?([^\s(){}]+)( [^\s(){}:]+)* : ')
SKIP = ('field', 'constructor', 'infix', 'infixr', 'pattern')


def code_lines(s):
    code = [l for l in s.split('\n')
            if l.strip() and not l.strip().startswith('--')]
    return [l for l in code
            if not re.match(r'\s*(open )?import |^module |^open ', l)]


def declared(l):
    m = DATA.match(l)
    if m:
        return [m.group(3)]
    m = SIG.match(l)
    if not m or m.group(2) in SKIP:
        return []
    return l.split(' : ')[0].split()


tot_code = tot_defs = 0
for arg in sys.argv[1:] if __name__ == '__main__' else []:
    path, _, only = arg.partition(':')
    code = code_lines(open(os.path.join(root, path)).read())
    if only:
        wanted, owner, kept = set(only.split(',')), None, []
        for l in code:
            names = declared(l)
            if names:
                owner = names[0]
            if owner in wanted:
                kept.append(l)
        code = kept
    defs = {n for l in code for n in declared(l)}
    print(f'{arg[:60]:60s} code lines {len(code):4d}  names {len(defs):3d}')
    tot_code += len(code)
    tot_defs += len(defs)
if __name__ == '__main__':
    print(f'{"total":60s} code lines {tot_code:4d}  names {tot_defs:3d}')

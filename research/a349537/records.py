"""Construct finite first-collision witnesses for the Lean bounded proof."""
from math import isqrt
from pathlib import Path
import json

def value(k):
    return 33*k*k*(k**3+1)

def prime(k):
    return k >= 2 and all(k%d for d in range(2,isqrt(k)+1))

def records(limit):
    vals = [value(i) for i in range(limit+2)]
    bound = 2
    previous = 4
    m = 4
    rows = []
    increases = []
    while bound < limit:
        m += 1
        seen = {}
        for j in range(1,limit+1):
            r = vals[j] % m
            if r in seen:
                if not prime(m):
                    assert j-1 <= bound
                    rows.append((m,seen[r],j,previous))
                break
            seen[r] = j
        reach = len(seen)
        if reach > bound:
            assert prime(m)
            increases.append((m,reach))
            previous, bound = m, reach
    return increases, rows

if __name__ == '__main__':
    rec, rows = records(128)
    print('record moduli',len(rec),'last',rec[-1],'excluded composites above 4',len(rows))
    Path(__file__).with_name('prefix128.json').write_text(json.dumps(dict(records=rec, collisions=rows),separators=(',',':')))

"""Compute only denominator one in a successor round using coprimality."""
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction
from math import isqrt
from pathlib import Path
import re
import sys
sys.set_int_max_str_digits(0)

@lru_cache(None)
def divisors(n):
    ds=[]
    for d in range(1,isqrt(n)+1):
        if n%d==0:
            ds.append(d)
            if d*d!=n: ds.append(n//d)
    return ds

def integer_successors(inputs):
    by_den=defaultdict(list);by_num=defaultdict(list);residues=defaultdict(list)
    for a,b in inputs:
        by_den[b].append(a);by_num[a].append(b);residues[b,a%b].append(a)
    ans={0}
    for a,b in inputs:
        for c in residues.get((b,(-a)%b),()):
            ans.add((a+c)//b)
        for c in residues[b,a%b]:
            if a>=c:ans.add((a-c)//b)
        if not a:continue
        for t in divisors(a):
            for c in by_den.get(t,()):
                if c%b==0:ans.add((a//t)*(c//b))
            for d in by_num.get(t,()):
                if d%b==0:ans.add((a//t)*(d//b))
    return ans

def load5():
    result=[]
    text=Path('CoverData.lean').read_text()
    for den,word in re.findall(r': Cover := \.leaf (\d+) \d+ 0x[0-9a-f]+ (0x[0-9a-f]+)',text):
        d=int(den); bits=int(word,16)
        while bits:
            bit=bits&-bits
            result.append((bit.bit_length()-1,d))
            bits^=bit
    return result

if __name__=='__main__':
    src=Path('Tables.lean').read_text().split('def table4 : List Frac := [')[1].split(']')[0]
    fourth=[(int(a),int(b)) for a,b in re.findall(r'\((\d+),(\d+)\)',src)]
    fifth=load5()
    assert integer_successors(fourth)=={a for a,b in fifth if b==1}
    ints=integer_successors(fifth)
    bounded=[x for x in sorted(ints) if x<=32768]
    print('fifth input:',len(fifth),'sixth integers:',len(ints),'bounded:',len(bounded),'large:',len(ints)-len(bounded),'first missing:',next(x for x in range(32769) if x not in ints),'max:',max(ints))
    Path('small-integers.mask').write_text(hex(sum(1<<x for x in bounded))+'\n')

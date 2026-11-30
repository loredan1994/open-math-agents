"""Bounded sixth-round numerators from addition/subtraction by a reachable integer."""
from pathlib import Path
import re
import sys
sys.set_int_max_str_digits(0)
rows={}
for d,mask in re.findall(r': Cover := \.leaf (\d+) \d+ 0x[\da-f]+ (0x[\da-f]+)',Path('CoverData.lean').read_text()):
    rows[int(d)]=int(mask,16)
def ones(bits):
    while bits:
        last=bits & -bits
        yield last.bit_length()-1
        bits ^= last
bound=32768
limit=(1<<(bound+1))-1
ints=list(ones(rows[1]))
size=0
for d,m in rows.items():
    assert d<=bound
    hi=m.bit_length()-1
    reverse=sum(1<<(hi-i) for i in ones(m))
    image=0
    for h in ints:
        t=h*d
        if t<=bound:image|=(m<<t)&limit
        if t<=hi:image|=(m>>t)&limit
        if t-hi<=bound:
            image|=((reverse<<(t-hi)) if t>=hi else (reverse>>(hi-t)))&limit
    size+=image.bit_count()
print('total distinct reduced outputs with both components at most 32768, including zero:',size)

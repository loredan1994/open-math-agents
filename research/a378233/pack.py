from pathlib import Path
import re,shutil
d=Path(__file__).resolve().parent
repo=d.parents[2]; stage=d/'stage'
for k in ('reductions','statements','proofs'): (stage/k).mkdir(parents=True,exist_ok=True)
for name in ('tools','data'):
 if not (stage/name).exists(): (stage/name).symlink_to(repo/name)
shutil.copy(repo/'statements/oeis-a378233.lean',stage/'statements')
def body(name,end=None):
 s=(d/(name+'.lean')).read_text()
 if end: s=s.split(end)[0]+'\nend PrimeGap378233\n'
 s='\n'.join(l for l in s.splitlines() if not l.startswith(('import ','#print ','noncomputable def pick ')))
 s=s.replace('[pick,','[')
 return re.sub(r'\bpick (\(k\+1\)|k)\b',lambda m:'(thePrime (a ('+m[1]+'+1)*a ('+m[1]+'+2)))',s)+'\n'
base='oeis-a378233.R1'
credit='-- A378233 was proposed by David James Sycamore and Michael De Vlieger.\n-- Sudharsan Rajendiran supplied its Lean statement.\n'
red=stage/'reductions'/(base+'.lean')
red.write_text('import OMAStatements.S_oeis_a378233\n'+credit+''.join(body(f) for f in ('History','Selector','KernelOrder','Split')))
shutil.copy(red,repo/'reductions')
child=stage/'proofs'/(base+'.H1.lean')
child.write_text('import OMAReductions.R_oeis_a378233_R1\n'+credit+body('FactorBirth')+body('BirthForm','theorem missing_predecessor_released')+body('PrimorialBound')+body('Multiples')+'\ntheorem OMA.solution : OMA.R_oeis_a378233_R1.H1 := fun _ hm N => PrimeGap378233.multiples_in_every_tail hm N\n')

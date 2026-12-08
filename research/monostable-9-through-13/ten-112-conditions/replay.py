"""Replay joint norm and secondary support conditions on tree 112."""
from pathlib import Path
import sys,os
here=Path(__file__).resolve().parent
baseline=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else here.parent/'ten-physical-roots'
sys.path[:0]=[str(here),str(baseline/'model')]
os.chdir(here)
from edge_prefix import model as full_model
from physical_primal import check
from norm_cell import model as norm_model
from fifth112 import candidates as fifth_candidates
from second112 import candidates
from second_ray import model as ray_model
from box_kernel import model as kernel_model
from foot import trees,get
from cov import certify

def replay():
    p=trees[112]
    o=(7,8,6,9)
    check(full_model(p,7,list(range(10)),o),get(Path('full-first-primal-112-7869.gz')))
    print('7869 exact feasible relaxation with all ten physical sources',flush=True)
    for key in ['7869','7896','8679','8697','8769','8796','8967','8976']:
        o=tuple(map(int,key)); j=o[0]
        if key in ['8679','8697','8967','8976']:
            for root in (0,1):
                f=Path(f'norm-edge112-013-{key}-{root}0.gz')
                assert certify(norm_model(p,j,[0,1,3],o,(root,0)),get(f))
            print(key,'norm 8 strictly greater than norm 7',flush=True)
        if key in ('8679','8697'):
            assert fifth_candidates(p,o)==[1,4,5]
            for k in (1,4):
                assert certify(full_model(p,j,[0,3],o+(k,)),get(Path(f'fifth112-03-{key}{k}.gz')))
            print(key,'fifth root projection uniquely attained by facet 5',flush=True)
        cs=candidates(p,o,5)
        for v in cs.copy():
            f=Path(f'second-ray112-5-035-{key}-{v}.gz')
            if f.exists():
                assert certify(ray_model(p,j,[0,3,5],o,5,v),get(f))
                cs.remove(v)
        if 1 in cs:cs.append(2)
        assert sorted(cs)==[0,1,2]
        print(key,'negative a5 support candidates',sorted(cs),flush=True)
    for tag,box in [('xnaa',(-1,0)),('xpaa',(0,1))]:
        cert=get(Path(f'kernel-box112-7869-0346-{tag}.gz'))
        assert certify(kernel_model(p,7,[0,3,4,6],(7,8,6,9),0,[(1,1),box,(-1,1),(-1,1)]),cert)
    print('7869 dependence of normals 0,3,4,6 excludes coefficient 0 as maximum absolute pivot')
if __name__=='__main__':replay()

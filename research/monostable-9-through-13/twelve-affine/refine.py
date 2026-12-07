"""Optional exact LRA fallback to discover a small rational Gordan certificate."""
import ctypes
import ctypes.util
import re
from affine import strict
def core(keys,rows):
    z=ctypes.CDLL(ctypes.util.find_library('z3'));p=ctypes.c_void_p;c=ctypes.c_char_p
    def fn(name,arg,ret):
        f=getattr(z,'Z3_'+name);f.argtypes=arg;f.restype=ret;return f
    cfg=fn('mk_config',[],p)();fn('set_param_value',[p,c,c],None)(cfg,b'unsat_core',b'true')
    ctx=fn('mk_context',[p],p)(cfg);fn('del_config',[p],None)(cfg)
    def run(cmd):return fn('eval_smtlib2_string',[p,c],c)(ctx,cmd.encode()).decode().strip()
    try:
        run('(set-logic QF_LRA)\n(set-option :timeout 6000)\n'+'\n'.join(f'(declare-const q{k} Real)' for k in range(6)))
        for i,k in enumerate(keys):
            run(f'(declare-const k{i} Bool)\n(assert (=> k{i} {strict(rows[k])}))')
        def solve(idx):return run('(check-sat-assuming ('+' '.join(f'k{i}' for i in idx)+'))')
        if solve(range(len(keys)))!='unsat':return []
        idx=[int(x) for x in re.findall(r'k(\d+)',run('(get-unsat-core)'))]
        for k in idx.copy():
            cand=[i for i in idx if i!=k]
            if solve(cand)=='unsat':idx=cand
        return [keys[i] for i in idx]
    finally:fn('del_context',[p],None)(ctx)

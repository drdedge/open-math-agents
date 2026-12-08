"""Use the retained-fan bound in a separate resumable size-eight search."""
from pathlib import Path
import fcntl,json,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from run import classify,RESEARCH,ORDER,path
import five_cone,nested
sys.path.insert(0,str(RESEARCH/'thirteen-ten-cut-00-02'))
import direct
def main():
    if not __debug__:raise RuntimeError('Assertions required.')
    five_cone.build=nested.build=direct.build
    with (HERE/'run.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        for pair in ORDER:
            dest=HERE/('%02d-%02d.json'%pair)
            if pair==(9,10) or dest.exists() or path(pair,8).exists():continue
            result=classify(pair,8)
            result['method']='retained-fan and removed-cap projected bounds'
            tmp=dest.with_suffix('.tmp')
            tmp.write_text(json.dumps(result,separators=(',',':'))+'\n')
            tmp.replace(dest)
            print(pair,len(result['rows']),len(result['unresolved_samples']),flush=True)
if __name__=='__main__':main()

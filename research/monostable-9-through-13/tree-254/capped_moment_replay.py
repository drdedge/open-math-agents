"""Verify coverage of all capped alternatives for the root minimum 7 of tree 254."""
import gzip
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from capped_check import start, outcomes, replay
from dual_check import verify

def load(path):
    return json.loads(gzip.decompress(path.read_bytes()))

def run():
    if not __debug__:
        raise RuntimeError('Run without -O.')
    w = [2,5,0,0,0,0,0,0,0]
    cases = dict(outcomes(start(), 0, w))
    elementary = load(ROOT / 'cap-254-7.json.gz')
    missing = set(cases) - set(elementary)
    assert missing == {'4,8,7','7,8,4','7,8,6'} and len(cases)==168
    assert len(elementary)==165
    for key, node in elementary.items():
        replay(cases[key], node)
    pending=[]
    for key in sorted(missing):
        path=ROOT / 'capped-parts' / (key + '.json.gz')
        if not path.exists():
            pending.append(key)
            continue
        d=load(path)
        assert d['tree']==254 and d['j']==7 and not d.get('extra')
        assert d['capped']==[[0,w,list(map(int,key.split(',')))]]
        verify(d)
    print('Verified',168-len(pending),'of 168 alternatives. Pending',pending)
    return not pending

if __name__=='__main__':
    sys.exit(0 if run() else 1)

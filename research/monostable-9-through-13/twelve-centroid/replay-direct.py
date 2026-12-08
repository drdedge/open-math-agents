"""Check exact root-column feasible witnesses on individual twelve-label templates."""
import gzip,json
from pathlib import Path
import profile
from templates import model
def run():
    targets=json.loads(Path('targets.json').read_text())
    checked=set()
    for p in Path('.').glob('feasible-*.json.gz'):
        key=p.name[9:].split('.')[0]
        tree,W=json.loads(gzip.decompress(p.read_bytes()))
        assert tree==targets[key] and key not in checked
        checked.add(key);tree=tuple(tree)
        profile.shape=lambda _:model(tree)
        assert profile.validate((1,)*len(tree),W)
    print('Verified',len(checked),'individual feasible lifted Gram witnesses.')
if __name__=='__main__':run()

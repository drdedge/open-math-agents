"""Check all facet-subset bounds through sorted row prefixes."""
import json
import runpy
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
LIB = runpy.run_path(str(HERE/'replay.py'))


def source_row(normal, centers, masses):
    return [h*(1 - LIB['dot'](normal, c)) for h, c in zip(masses, centers)]


def check_subsets(row, masses):
    assert sum(masses) == sum(row) == 1 and min(masses) > 0
    t = m = F(0)
    for i in sorted(range(len(row)), key=lambda j: row[j]/masses[j], reverse=True):
        t += masses[i]
        m += row[i]
        assert (5*t-m)**3 >= 64*t**4
    return sum(max(a-b, 0) for a, b in zip(row, masses))


def compare_prism():
    d = F(10, 19)
    raw = [(1,0,0), (-1,0,0), (0,1,0), (0,-1,0),
           (d,d,0), (-d,d,0), (-d,-d,0), (d,-d,0), (0,0,1), (0,0,-1)]
    normals, H, centers, _ = LIB['geometry'](raw, condition=False)
    h = [v/3 for v in H]
    offsets = [F(9,10)]*2 + [F(-9,10)]*2 + [0]*6
    changed = [(x, y, z+b) for (x,y,z), b in zip(centers, offsets)]
    LIB['check_flow'](normals, H, changed)
    true = check_subsets(source_row(normals[8], centers, h), h)
    altered = source_row(normals[8], changed, h)
    variation = sum(max(a-b, 0) for a, b in zip(altered, h))
    assert true == F(1,6) < F(27,64) < variation == F(523,1194)
    print(f'Prism top row: true total variation {true}, altered {variation}, limit 27/64.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    families = [('ten-affine-controls', [324,341,707,712,713,715,716,717,718], 'inputs'),
                ('ten-affine-seven', [545,546,547], 'inputs'),
                ('ten-conditioned', [545,546,547], 'controls')]
    rows = 0
    for folder, labels, subdir in families:
        for label in labels:
            path = HERE.parent/folder/subdir/f'{label}.json'
            _, raw = json.loads(path.read_text())
            normals, H, centers, _ = LIB['geometry'](raw)
            masses = [v/3 for v in H]
            for normal in normals:
                variation = check_subsets(source_row(normal, centers, masses), masses)
                assert variation <= F(27,64)
                rows += 1
    print(f'All subset bounds verified on {rows} genuine ten-face source rows.')
    compare_prism()

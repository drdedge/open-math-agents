"""Replay the exact facet-source bounds and the separating control."""
import runpy
from pathlib import Path

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    for name in ('contact.py','prism.py','source_bounds.py'):
        runpy.run_path(str(Path(__file__).with_name(name)))['main']()

# Joint search over shape and metric

The search starts with each single face deletion of Reshetov’s 14-face example. It computes the uniform centroid and its derivatives in a balanced coordinate system. For a fixed blocker tree it chooses a trace-normalized positive definite affine metric and varies the support planes to increase the smallest signed blocker margin. Each strictly positive numerical result is rounded and checked with rational coordinates.

Run `python -I -B replay.py` to check the saved control using only the standard library. It was the highest numerical margin in the initial 28 trials (14 deletions and two root choices). In exact arithmetic its 13 active faces form a polyhedron with 22 vertices and three stable faces. This individual verdict leaves the general 13-face question open.

To repeat the search, compile the centroid kernel from this directory with `c++ -O3 -std=c++17 -shared -fPIC ../nine-constructions/geometry.cpp -o ../nine-constructions/geometry.so`, then run `python -B search.py` with NumPy, SciPy, and Clarabel installed. New trials append to `attempts.jsonl` in the working directory.

All 112 rationalized bodies from the four search passes are saved, including candidates with a negative proposed blocker margin. Running `python -I -B all_trials.py` integrates the true homogeneous centroid and tests *every* possible blocker of every facet. Exactly three of these bodies have two stable faces. The others have at least three.

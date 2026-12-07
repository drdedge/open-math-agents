"""Covariance tangents from the two ends of a three-dimensional projection."""
from moment_base import dot, vector, sum_forms as add
def rows(keys, probes, slacks):
    ids={tuple(key):i for i,key in enumerate(keys)}
    for ray,face in probes:
        d=dot(ray,vector(face))
        for i in slacks:
            e=dot(ray,vector(i))
            total={45*ids[k,i+1,i+1]+q:v for k in range(9) if k!=i for q,v in d.items()}
            for n in range(1,10):
                # Tangent at u=n/3, for 40 Cii >= 3 A²−2A+3.
                yield add((24,total),(n*n-81,d),(6*n-6,e))

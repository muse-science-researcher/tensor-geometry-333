
from itertools import product, combinations
from collections import Counter
import numpy as np

H = np.array([[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]])
assert np.array_equal(H @ H.T, 4*np.eye(3))
assert not H.sum(axis=1).any()
cells = list(product([1,-1], repeat=4))
counts, faces, edges = Counter(), set(), Counter()
for s in cells:
    vertices = H.T * np.array(s)[:,None]
    a,b,c = vertices[1:] - vertices[0]
    flat = int(a @ np.cross(b,c)) == 0
    assert flat == (sum(s)==0)
    counts[s.count(-1)] += 1
    if flat:
        fixed = np.flatnonzero(np.ptp(vertices, axis=0)==0)
        assert len(fixed)==1
        j = int(fixed[0])
        faces.add((j,int(vertices[0,j])))
        assert len(set(map(tuple,vertices)))==4
for s,t in combinations(cells,2):
    if sum(a!=b for a,b in zip(s,t))==1:
        edges[min(s.count(-1),t.count(-1))] += 1
assert [counts[j] for j in range(5)] == [1,4,6,4,1]
assert [edges[j] for j in range(4)] == [4,12,12,4]
assert faces == set(product(range(3),[-1,1]))
print("PASS")

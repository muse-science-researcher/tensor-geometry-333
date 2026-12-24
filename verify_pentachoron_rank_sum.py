
import numpy as np
I = np.eye(3, dtype=int)
M = np.einsum('jk,lm,ni->ijklmn', I, I, I)
U = np.einsum('ij,kl,mn->ijklmn', I, I, I)
def F(T):
    return T.transpose(5,2,3,0,1,4).reshape(27,27)
Q = F(U)
assert np.array_equal(F(M), np.eye(27, dtype=int))
assert np.array_equal(Q @ Q, Q) and np.trace(Q) == 3

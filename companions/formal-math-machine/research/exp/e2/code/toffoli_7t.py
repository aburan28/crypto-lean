"""Standard 7-T, 6-CNOT Clifford+T decomposition of the Toffoli gate (verified numerically in logs).
Phase polynomial: 4*a*b*c = (a xor b xor c) + (a+b+c) - (a xor b) - (a xor c) - (b xor c)."""
def ccz(a, b, c):
    return [('T',(a,)),('T',(b,)),('T',(c,)),
            ('CNOT',(a,b)),('Tdg',(b,)),('CNOT',(b,c)),('T',(c,)),('CNOT',(a,c)),('Tdg',(c,)),
            ('CNOT',(b,c)),('Tdg',(c,)),('CNOT',(a,b)),('CNOT',(a,c))]

def toffoli(a, b, c):
    """Toffoli with controls a, b and target c (time order)."""
    return [('H',(c,))] + ccz(a, b, c) + [('H',(c,))]

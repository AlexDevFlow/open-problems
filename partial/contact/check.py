"""Rebuild outgoing transitions one state at a time without array bit operations."""
from run import certify,K,SCALE,BIRTH,UNIT

if __name__ == '__main__':
    iterations,maximum,x = certify(audit=True)
    print("Vectorized iteration and maximum",iterations,maximum,flush=True)
    values = x.tolist()
    high = None
    for s,base in enumerate(values):
        tail = f"{s:0{K}b}"
        row = "1" + tail + "1"*(K+1)
        shift = row.index("1",1)
        right = int(row[:K],2)
        left = int(row[shift+1:shift+1+K],2)
        total = BIRTH*(values[right]+SCALE-base)+UNIT*(values[left]-shift*SCALE-base)
        for i in range(1,K+1):
            if row[i] == '1':
                to = s - 2**(K-i)
                total += UNIT*(values[to]-base)
            else:
                to = s + 2**(K-i)
                for j in (i-1,i+1):
                    if row[j] == '1':
                        total += BIRTH*(values[to]-base)
        if total >= 0:
            raise ValueError((s,total))
        high = max(total,high) if high is not None else total
    if high != maximum:
        raise ArithmeticError("maxima differ")
    print("Scalar integer verification passed on",len(values),"states")

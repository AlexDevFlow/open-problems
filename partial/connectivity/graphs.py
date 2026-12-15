"""Generate one representative per connected graph by vertex augmentation."""
from pathlib import Path
import pynauty
def key(n,edges):
    adj={i:[] for i in range(n)}
    for a,b in edges:
        adj[a].append(b)
        adj[b].append(a)
    return pynauty.certificate(pynauty.Graph(n,directed=False,adjacency_dict=adj))
def graphs(n):
    gs=[()]
    for size in range(2,n+1):
        lookup={}
        for g in gs:
            for mask in range(1,1<<(size-1)):
                h=g+tuple((i,size-1) for i in range(size-1) if mask>>i&1)
                k=key(size,h)
                if k not in lookup:lookup[k]=h
        gs=list(lookup.values())
        print(size,len(gs),sum(1<<len(g) for g in gs),flush=True)
        with open(f'graphs{size}.txt','w') as f:
            for g in sorted(gs,key=len):
                print(size,len(g),*(x for e in g for x in e),file=f)
if __name__=='__main__':graphs(8)

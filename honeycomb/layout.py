"""Add row/column cut diagrams, page furniture and links to the typeset note."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from pdfrw import PdfReader
from pdfrw.buildxobj import pagexobj
from pdfrw.toreportlab import makerl

pages=PdfReader('tmp/pdfs/honeycomb.pdf').pages
assert len(pages)==3
w,h=map(float,pages[0].inheritable.MediaBox[2:])
c=Canvas('output/pdf/Honeycomb-entropy.pdf', pagesize=(w,h))
c.setTitle('Twenty decimal places for the monomer-dimer entropy of the honeycomb lattice')
c.setAuthor('Research note')
blue=HexColor('#075D65')
dark=HexColor('#15273B')
accent=HexColor('#CC5623')
def graph(cx, horizontal):
    c.saveState()
    x0=cx-80
    top=h-366
    def point(i,j):
        return x0+j*16,top-12*i
    for i in range(6):
        for j in range(11):
            for di,dj in [(0,1),(1,0)]:
                if i+di>=6 or j+dj>=11 or di and (i+j)%2:
                    continue
                on=(di and i==2 and j in [2,6,10] if horizontal else dj and j==4 and i in [0,2,3])
                c.setStrokeColor(blue if on else HexColor('#95AAB2'))
                c.setLineWidth(3.6 if on else 0.9)
                c.line(*point(i,j),*point(i+di,j+dj))
    c.setFillColor(dark)
    for i in range(6):
        for j in range(11):
            c.circle(*point(i,j),1.6,fill=1,stroke=0)
    c.setDash(3,2)
    c.setLineWidth(1.25)
    c.setStrokeColor(accent)
    if horizontal:
        c.line(cx-92,top-30,cx+92,top-30)
    else:
        c.line(cx-8,top+6,cx-8,top-66)
    c.setFillColor(blue)
    c.setFont('Helvetica-Bold',8)
    c.drawCentredString(cx,top+11, 'ROW CUT' if horizontal else 'COLUMN CUT')
    c.restoreState()
for n,(page,title) in enumerate(zip(pages,['Entropy bound','Transfer matrices','Exact certification']),1):
    c.bookmarkPage('page'+str(n))
    c.addOutlineEntry(title,'page'+str(n))
    c.doForm(makerl(c,pagexobj(page)))
    if n==1:
        graph(174, True)
        graph(w-174,False)
    c.setFillColor(blue)
    c.setFont('Helvetica-Bold',9)
    c.drawString(68,h-43,'STATISTICAL MECHANICS    /    RESEARCH NOTE')
    c.setFont('Helvetica',9)
    c.drawRightString(w-68,h-43,'14 DEC 2026')
    c.setStrokeColor(HexColor('#99BCBC'))
    c.setLineWidth(0.65)
    c.line(68,h-54,w-68,h-54)
    c.line(68,53,w-68,53)
    for x,label,url in [(68,'[1]  Matching measure','https://arxiv.org/abs/1405.6740'),(189,'[2]  Tensor networks','https://arxiv.org/abs/2609.07899'),(305,'[3]  Problem statement','https://lefttosolve.com/physics/p/honeycomb-lattice-monomer-dimer-entropy')]:
        c.drawString(x,36,label)
        c.linkURL(url,(x,32,x+98,46))
    c.setFont('Helvetica-Bold',9)
    c.drawRightString(w-68,36,f'{n}   /   3')
    c.showPage()
c.save()

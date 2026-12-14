"""Compose the four TeX pages with consistent navigation and source links."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from pdfrw import PdfReader
from pdfrw.buildxobj import pagexobj
from pdfrw.toreportlab import makerl

pages=PdfReader('tmp/pdfs/bell.pdf').pages
if len(pages)!=4:
    raise ValueError(f'Unexpected pagination: {len(pages)}')
dst='output/pdf/Bell-setting-bound.pdf'
c=Canvas(dst, pagesize=tuple(map(float,pages[0].inheritable.MediaBox[2:])))
c.setTitle('The Bell setting bound is sharp for finite-dimensional quantum correlations')
c.setAuthor('Research note')
for n,(page,title) in enumerate(zip(pages,['Theorem and two-qubit experiment','Bell inequalities','State and local models','Weight construction']),1):
    w,h=map(float,page.inheritable.MediaBox[2:])
    c.bookmarkPage('page'+str(n))
    c.addOutlineEntry(title,'page'+str(n))
    c.doForm(makerl(c,pagexobj(page)))
    c.setFillColor(HexColor('#075D65'))
    c.setFont('Helvetica-Bold',9)
    c.drawString(68,h-43,'QUANTUM INFORMATION    /    RESEARCH NOTE')
    c.setFont('Helvetica',9)
    c.drawRightString(w-68,h-43,'14 DEC 2026')
    c.setStrokeColor(HexColor('#99BCBC'))
    c.setLineWidth(.65)
    c.line(68,h-54,w-68,h-54)
    c.line(68,53,w-68,53)
    c.setFont('Helvetica',9)
    c.drawString(68,36,'Problem statement')
    c.linkURL('https://lefttosolve.com/physics/p/sharp-quantum-bell-setting-bound',(68,31,151,47))
    c.drawString(167,36,'Source paper [1]')
    c.linkURL('https://arxiv.org/abs/2611.37893v1',(167,31,249,47))
    c.setFont('Helvetica-Bold',9)
    c.drawRightString(w-68,36,f'{n}   /   4')
    c.showPage()
c.save()

# /// script
# requires-python = ">=3.11"
# dependencies = ["pypdf", "reportlab"]
# ///
"""Rebuild the typeset note with Tectonic, ReportLab and pypdf. Run from project root."""

from io import BytesIO
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from pypdf import PdfReader, PdfWriter
from reportlab.lib.colors import HexColor
from reportlab.pdfgen import canvas


def page_marks(index, section, count):
    stream = BytesIO()
    page = canvas.Canvas(stream, pagesize=(612, 792))
    page.setFont("Helvetica-Bold", 9)
    page.setFillColor(HexColor("#006A68"))
    page.drawString(73.44, 749, "A60     /     QUANTUM WALKS")
    page.setFillColor(HexColor("#435E6A"))
    page.setFont("Helvetica", 9)
    page.drawRightString(538.56, 749, section)
    page.setLineWidth(0.65)
    page.setStrokeColor(HexColor("#A5BBB9"))
    for y in [740, 62]:
        page.line(73.44, y, 538.56, y)
    page.drawString(73.44, 45, "Uniform average mixing   /   Research article")
    page.drawRightString(538.56, 45, f"{index}   /   {count}")
    page.save()
    return PdfReader(stream).pages[0]


def main():
    with TemporaryDirectory() as work:
        subprocess.run(["tectonic", "A60.tex", "--outdir", work], check=True)
        pdf = PdfReader(BytesIO((Path(work) / "A60.pdf").read_bytes()))
    sections = [
        "Classification", "Forced moments", "Representative modes", "Exact positive times",
        "Cyclotomic reduction", "Small primes", "Large primes", "The triple relations",
        "Two polynomial squares", "Even-band costs", "Interacting primes",
        "Seven-term lines", "Five-term lines", "Odd moduli", "The triple correction",
        "The last modulus", "Context and sources",
    ]
    writer = PdfWriter()
    for i, (page, title) in enumerate(zip(pdf.pages, sections, strict=True), 1):
        writer.add_page(page).merge_page(page_marks(i, title, len(sections)))
        writer.add_outline_item(title=title, page_number=i - 1)
    writer.add_metadata({
        "/Title": "Uniform average mixing on paths and parity collisions",
        "/Author": pdf.metadata.author,
        "/Subject": "Open Quantum Problems A60",
    })
    out = Path("output/pdf/A60.pdf")
    out.parent.mkdir(parents=True, exist_ok=True)
    with out.open("wb") as f:
        writer.write(f)


if __name__ == "__main__":
    main()

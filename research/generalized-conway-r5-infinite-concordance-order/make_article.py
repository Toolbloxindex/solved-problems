"""Typeset the frozen Stage 6 proof with the approved article template."""
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parent
proof = (root.parent / 'STAGE-6-PROOF.md').read_text()
statements = proof.split('## 1. Statements and scope', 1)[1].split('Golla–Pinzón-Caicedo, Theorem 1.3', 1)[0].strip()
body = '## ' + proof.split('## 2. ', 1)[1].split('## 6. Verification and replay', 1)[0].strip()
body = re.sub(r'^## [345]\. ', '## ', body, flags=re.MULTILINE)
citations = {
    'Family definition and Conjecture 1.4': r'\cite[Figure~2 and Conjecture~1.4]{GP}.',
    'Sano, Definition 4.16': r'\cite[Definition~4.16, Proposition~4.88, Corollary~4.90 and Theorem~5.42]{Sano}, \cite[equation~(2.3) and Lemma~2.15]{DLS} and \cite[Section~3 and Lemmas~2--3]{CorreiaOrder}.',
    'Stage 4, Lemma 2': r'\cite[Lemma~3]{CorreiaOrder}.',
    'Golla–Pinzón-Caicedo, Figure 2': r'\cite[Figure~2]{GP}.',
    'Upper normal form and endpoint': r'\cite[Section~3.2]{CorreiaOrder}, \cite[Remark~20]{DKLT} and \cite[Section~3]{BGXL}.',
    'Two-strand cancellation and its final saddle': r'\cite[Section~3.2]{CorreiaOrder} and \cite[Lemmas~4.1--4.2]{BN}.',
    'Circle and marked-split replay': '',
    'Stage 2, operator transfer': r'\cite[Transferring the operator]{CorreiaSliceThree}, \cite[Lemma~5]{CorreiaOrder} and \cite[Proposition~4.93 and Corollary~4.94]{Sano}.',
    'Rank certificates': '',
    'Bracket recurrence from Stage 3': r'\cite[Theorem~1.2]{OSMutation} and \cite[Theorem~1.2]{OSGenus}.',
}
labels = {'theorem 1': 'thm:order', 'proposition 2': 'prop:support', 'proposition 3': 'prop:cutoff'}

def convert(markdown):
    tokens = {}

    def replace_links(match):
        latex, = (value for label, value in citations.items() if label in match[0])
        if not latex:
            return ''
        key = f'CITATIONTOKEN{len(tokens)}Z'
        tokens[key] = latex
        return key

    markdown = re.sub(r'\[[^\]\n]+\]\([^\n)]+\)(?: · \[[^\]\n]+\]\([^\n)]+\))*', replace_links, markdown)
    converted = subprocess.run(['pandoc', '-f', 'markdown+tex_math_single_backslash+raw_tex', '-t', 'latex'],
                               input=markdown, text=True, capture_output=True, check=True).stdout
    for key, value in tokens.items():
        converted = re.sub(r'\.\s+' + key, lambda _: ' ' + value, converted)
    assert 'CITATIONTOKEN' not in converted
    return converted

intro = r'''\input{paper-standard.tex}
\newtheorem{proposition}[theorem]{Proposition}
\begin{document}
\maketitle
\begin{abstract}
\PaperAbstract
\end{abstract}

\section{Introduction}

Piccirillo proved that the Conway knot is smoothly non-slice
\cite{Piccirillo}. Golla and Pinzón-Caicedo define the two-parameter
family \(C_{r,n}\) in the left panel of Figure~2 of their September 17, 2026
preprint. Their Theorem~1.3 gives infinite order in smooth concordance
for \(C_{2,n}\) with \(n\ne0\). Conjecture~1.4 asks for infinite order for
\(r,n\ne0\) \cite[Theorem~1.3 and Conjecture~1.4]{GP}. Donatone, Kegel,
Lewark and Truöl give an independent proof for \(r=2\) using satellite
monotonicity \cite[Remark~20]{DKLT}. Boehnke, Gillis, Liu and Xue record
that \(r\in\{-2,-1,0,1\}\) or \(n=0\) gives the unknot, and that
\(C_{r,n}=C_{-r-1,n}\) and changing the sign of \(n\) takes the mirror
\cite[Section~3 and equation~(9)]{BGXL}. The nontrivial range is thus
\(r\ge2\), \(n\ne0\), up to the parameter symmetry.

Sano's December 1, 2026 preprint establishes individual-copy smooth
non-sliceness for three absolute twists at \(r=3\) and one at \(r=4\)
\cite[Theorem~3]{Sano}. The previous concordance-order papers treat
all nonzero twists at \(r=3\) and \(r=4\)
\cite{CorreiaOrder,CorreiaOrderFour}. The literature checked on December 5,
2026 yielded no earlier proof for the \(r=5\) order claim.

We establish infinite order for every nonzero twist at \(r=5\).
We use the characteristic-three tensor obstruction and the prior
signed-saddle transfer \cite{CorreiaOrder,CorreiaSliceThree}.
A two-diagonal support theorem for all \(r\ge2\) and a cutoff for each
fixed \(r\) reduce the remaining work at \(r=5\) to three finite seeds.

\section{Statement of results}

'''

result_tex = []
for paragraph in statements.split('\n\n'):
    match = re.fullmatch(r'\*\*(Theorem 1|Proposition 2|Proposition 3)\.\*\* (.*)', paragraph)
    assert match, paragraph
    heading, text = match.groups()
    environment = heading.split()[0].lower()
    label = labels[heading.lower()]
    result_tex.append(fr'\begin{{{environment}}}\label{{{label}}}' + '\n' + convert(text) + fr'\end{{{environment}}}')

body = convert(body).replace('completes Proposition 2', r'completes Proposition~\ref{prop:support}')
body = body.replace('proves Proposition 3 using Proposition 2', r'proves Proposition~\ref{prop:cutoff} using Proposition~\ref{prop:support}')
body = re.sub(r'The\s+Seifert genus is nine by Ozsváth--Szabó, Theorem 1.2, separating the\s+branch from', 'The top Alexander grading is nine by Ozsváth--Szabó, Theorem 1.2 of the mutation paper. Their genus-detection theorem makes this the Seifert genus, separating the branch from', body)
body = re.sub(r'by Proposition\s+3', lambda _: r'by Proposition~\ref{prop:cutoff}', body).replace('proves Theorem 1', r'proves Theorem~\ref{thm:order}')
for source, dest in [('the characteristic-three argument from Stage 4, §2', 'the characteristic-three argument of the earlier paper'),
                     ('Applying §2', r'Applying Section~\ref{the-connected-sum-obstruction}')]:
    body = body.replace(source, dest)
result_text = '\n\n'.join(result_tex).replace('§3', r'Section~\ref{support-for-every-lower-box-parameter}').replace('§2', r'Section~\ref{the-connected-sum-obstruction}')

end = r'''

\section{Computation}

The Python 3.14.4 five-box computation constructs reduced Frobenius
matrices from the port pairing, uses augmented-matrix rank subtraction
on cycles modulo boundaries, and checks \(d^2=0\), \(dE=Ed\) and
vanishing of the induced \(E^3\). For \(E^j\), the augmented matrix takes
\((x,y)\) to \((dx,E^jx+dy)\), where \(dy\) ranges over target boundaries.
Subtract the rank of \(d\) on \(x\) and the target boundary rank from
its rank to get the induced rank. The four five-box calculations used
21.32 CPU seconds and 45,556 KiB peak RSS on an Intel Core i5-10400.

A separate Rust 1.96.0 run starts from PD codes derived by a different
port transcription. It uses the cut-tangle YUI backend at commit
\nolinkurl{5fa6f2765db65763297a3497c6e5a03d07cf50fd}
\cite[Proposition~4.93, Corollary~4.94 and Algorithm~6.1]{Sano}.
The JSON Lines exports store diagram digests, bigradings and the sparse
scalar and marked-dot coefficients of the differential and operator.
The reduced differential vanishes after taking the marked-dot quotient,
so the exported operator gives ranks directly. The checker verifies
\(dE=Ed\) before the quotient, all gradings, reduced nilpotence, agreement
in every bidegree and both Jordan reconstructions. The four YUI cases
used 33.20 CPU seconds in total, exclusive of the compiler build. Both
paths share Figure~2 and the ordinary dotted Frobenius model.

The independent AI review reconstructed the smoothing-column differential
using connected components and circle overlaps. It checked the result at
every exterior mark and expanded the saved minors by the Leibniz formula.
Its raw-box route recalculated the four negative cases and the mirror
controls \(n=1,3\). At \(k=6,8\) it also projected the assembled chains along
the three cutoffs and checked that ranks from cycles modulo boundaries
in the quotients matched the full ranks. The raw-box driver reuses the
credited earlier review's box reducer and surface code. The independent
integer bracket calculation checks the exponent intervals used for the
Jones breadth. The archive documents these dependencies and the replay
commands. The empirical value \(a_r=-1\) for \(2\le r\le8\) is a diagnostic.
A uniform value of \(a_r\) and uniform seed ranks for larger \(r\) remain open.

From the extracted certificate archive, run the following to replay
all the frozen hashes and rank output with Python 3.14.4.
\begin{verbatim}
nice -n 10 sha256sum --check data/stage6-sha256.txt
nice -n 10 python3 -I -B code/stage6_verify.py > replay.json
cmp replay.json data/stage6-verification.json
\end{verbatim}
The archive's \texttt{REPLAY.md} gives the certificate schema and further
reproduction commands. The GitHub release path is
\path{research/generalized-conway-r5-infinite-concordance-order}.

\PaperDeclarations
The PDF is distributed under the same CC BY 4.0 licence as the text.
\section*{Acknowledgements}
We credit Golla and Pinzón-Caicedo for specifying the family and posing
the concordance-order question, Sano for the reduced obstruction and YUI,
and Bar-Natan for the local reductions. We thank the contributors to
Spherogram for diagram tooling. A separate Codex session reviewed the
argument and developed the independent boundary, rank and bracket checks.
\PaperReferences
\end{document}
'''

(root / 'generalized-conway-r5-infinite-concordance-order.tex').write_text(intro + result_text + '\n\n' + '\\section{Methods and proofs}\n\n' + body + end)

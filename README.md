# Forschungsprojekt Riemann Hypothese

[Deutsch](#deutsch) · [English](#english) · [Quellen / References](#quellen-und-werkzeuge--references-and-tools) · [Lizenz / License](#projektlizenz--project-licensing)

## Deutsch

Das Projekt untersucht, was sich aus Restklassen, Siebverfahren und der Verteilung von Primzahlen über Primzahllücken, den nächsten Primzahlnachfolger und die exakte Primzahlzählung $\pi(x)$ ableiten lässt. Die Riemannsche Vermutung bildet den mathematischen Kontext. Ein Beweis der Vermutung wurde im Projekt bislang nicht erzielt.

### Erkenntnishistorie

- **Phasen 1–7 · Primzahllücken.** Experimente mit Sieben und Restklassen zeigten, dass bekannte Restklassen die Vorhersage im Test verbessern können. Der Gewinn durch nur indirekt erschlossene Restinformationen war deutlich kleiner. Bei seltenen Restklassen können rückblickend ausgewählte Regeln zu überhöhten Trefferquoten führen.
- **Phasen 8–14 · Von der Vorhersage zur Zählung.** Untersucht wurden endliche Zeta-Spektren, verschiedene Modelle für Primzahlabfragen und schließlich eine exakte Zählformel mit Ramanujan-Summen.
- **Phasen 15–16 · Exakte Rekonstruktion und Lean.** Die Reduktion führt gewichtete Summen auf ungewichtete arithmetische Zählabfragen zurück. Der in Lean geprüfte Satz `primeCountFromArithmeticCounts` liefert exakt $\pi(x)$ unter expliziten Voraussetzungen an Zählwerte, Koeffizienten, Moduln und Fehlergrenzen. Die Referenzimplementierung wurde für $0\le x\le128$ gegen ein separates Sieb geprüft.

### Mögliche nächste Schritte

1. Die Erzeugung der Koeffizientenintervalle in Lean formalisieren und den Zähler mit der Rekonstruktion verbinden.
2. Korrektheit, Laufzeit und Speicherbedarf der vollständigen Berechnung nachweisen und ihre Ergebnisse mit etablierten Primzahlzählern vergleichen.
3. Untersuchen, welche rigorosen Fehlerschranken bei der Primzahlzählung aus endlich vielen Zeta-Nullstellen folgen und welche zusätzlichen Voraussetzungen dafür nötig sind.

## English

This project studies what residue classes, sieves, and the distribution of primes can tell us about prime gaps, the next prime, and the exact prime-counting function $\pi(x)$. The Riemann hypothesis provides the mathematical context. The project has yet to establish a proof of the hypothesis.

### Research history

- **Phases 1–7 · Prime gaps.** Experiments with sieves and residue classes showed that known residues can improve predictions on test data. Indirectly inferred residue information yielded a much smaller gain. Selecting rules retrospectively for sparsely observed residue classes can inflate hit rates.
- **Phases 8–14 · From prediction to counting.** The project explored finite zeta spectra, several prime-query models, and eventually an exact counting formula based on Ramanujan sums.
- **Phases 15–16 · Exact reconstruction and Lean.** The reduction expresses weighted sums through unweighted arithmetic counting queries. The Lean-checked theorem `primeCountFromArithmeticCounts` yields exact $\pi(x)$ under explicit assumptions on counts, coefficients, moduli, and error bounds. The reference implementation was checked against a separate sieve for $0\le x\le128$.

### Possible next steps

1. Formalize the generation of coefficient intervals in Lean and connect the counting backend to the reconstruction.
2. Prove correctness, runtime, and space bounds for the full computation and compare its results with established prime-counting implementations.
3. Investigate which rigorous prime-counting error bounds follow from finitely many zeta zeros and which additional assumptions they require.

## Quellen und Werkzeuge / References and tools

### Fachliteratur / Research literature

- **Riemannsche Vermutung / Riemann hypothesis.** Offizielle Problemstellung / official problem statement. [Clay Mathematics Institute](https://www.claymath.org/millennium/riemann-hypothesis/)
- **Primzahllücken, Siebe und Nachfolger / Prime gaps, sieves, and successors (Phasen / phases 7–10).** [Tao, *Some Sieve Theory*, Satz / Theorem 30](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/) · [Gafni & Tao, *Rough Numbers Between Consecutive Primes*, §2](https://arxiv.org/html/2508.06463v1#S2.E14) · [Baker, Harman & Pintz, *The Difference Between Consecutive Primes, II*](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf) · [Goertzel & Lauritzen, *Prime Successor Irreducibility*](https://arxiv.org/abs/2605.12504)
- **Zeta-Spektrum / Zeta spectrum (8–9).** Explizite Formel, Nullstellenzählung und verwandter Rekonstruktionsansatz / explicit formula, zero counting, and a related reconstruction approach. [ICTS, Guinand–Weil formula](https://www.icts.res.in/sites/default/files/seminar%20doc%20files/ICTS_India_V2.pdf#page=58) · [Hasanalizade, Shen & Wong, *Counting Zeros of the Riemann Zeta Function*](https://arxiv.org/abs/2107.06506) · [Elsayed, Preprint zur Rekonstruktion aus Zeta-Nullstellen / preprint on reconstruction from zeta zeros](https://www.preprints.org/manuscript/202611.2672)
- **Vergleichsverfahren / Reference algorithms (9 & 14–15).** [Lagarias & Odlyzko, *Computing π(x): An Analytic Method*](https://websites.umich.edu/lagarias/doc/compute.pdf) · [Agrawal, Kayal & Saxena, *PRIMES is in P*](https://annals.math.princeton.edu/2004/160-2/p12)
- **Randomisierte Isolation und Restklassenabfragen / Randomized isolation and residue queries (11–12).** [Valiant & Vazirani, *NP is as Easy as Detecting Unique Solutions*](https://ics.uci.edu/~vazirani/ValVaz.pdf) · [Giorgi, Grenet, Perret du Cray & Roche, *Sparse Polynomial Interpolation and Division in Soft-linear Time*](https://arxiv.org/abs/2202.08106)
- **Arithmetische Netze und Zählalgorithmen / Arithmetic networks and counting algorithms (11–16).** [Anthropic, 3-SAT-Zählverfahren / 3-SAT counting algorithm, Manuskript und Lean / manuscript and Lean](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/README.md) · [Tulsyan, Primzahlparität / prime-counting parity](https://hexagonmath.org/pdf/2611.00116v1) · [Tulsyan, Schranken der Zählverfahren / barriers for the counting engines](https://hexagonmath.org/pdf/2611.00149) · [Tulsyan, ArithNet-Anwendungen / ArithNet applications, v2](https://hexagonmath.org/pdf/2611.00115v2)
- **Tensor-Kontraktion und Multiplikationskodierung / Tensor contraction and multiplication encoding (13–14).** [OpenAI, *The Exponential Time Hypothesis is False*, Anhang / Appendix D](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-reduction.tex) · [Umfang der Lean-Formalisierung / scope of the Lean formalization](https://github.com/openai/math/blob/main/lean/docs/378.md) · [Akshima et al., Multiplikationskodierung / multiplication encoding](https://github.com/bochum-crypto/subexponential-ecdl/blob/main/subexponential-ecdl.pdf) · [Shunia, *An Improved Subexponential Bound for Deterministic Integer Factorization*](https://hexagonmath.org/pdf/2610.00711v1)
- **Ramanujan-Summen und Möbius-Inversion / Ramanujan sums and Möbius inversion (14–16).** [NIST DLMF §27.10](https://dlmf.nist.gov/27.10) · [NIST DLMF §27.5](https://dlmf.nist.gov/27.5)

### Datengrundlage / Data sources

In Phase 9 wurden Ordinaten von Zeta-Nullstellen aus Andrew Odlyzkos Tabellen verwendet. Die Python-Experimente berechnen für kleinere Tests außerdem Ordinaten mit `mpmath.zetazero`. / Phase 9 used ordinates from Andrew Odlyzko’s zeta-zero tables. The Python experiments also compute ordinates with `mpmath.zetazero` for smaller tests. [Odlyzko, *Tables of Zeros of the Riemann Zeta Function*](https://www-users.cse.umn.edu/~odlyzko/zeta_tables/) · [mpmath, *Zeta Functions*](https://mpmath.org/doc/current/functions/zeta.html)

### Software und Forschungsassistenz / Software and research assistance

| Werkzeug / Tool | Einsatz / Use | Originalquelle und Lizenz / Upstream source and license |
| --- | --- | --- |
| Python 3 | Numerische Experimente und Referenzrechnungen / numerical experiments and reference computations | [Python Software Foundation, Python-Lizenz / Python license](https://docs.python.org/3/license.html) |
| NumPy 2.3.5 (Phase 6) | Arrays, Siebe und Auswertung / arrays, sieves, and analysis | [NumPy](https://numpy.org/) · [BSD-3-Clause](https://github.com/numpy/numpy/blob/v2.3.5/LICENSE.txt) |
| SciPy | Numerische Integration, Optimierung und Spezialfunktionen / numerical integration, optimization, and special functions | [SciPy](https://scipy.org/) · [BSD-3-Clause](https://github.com/scipy/scipy/blob/main/LICENSE.txt) |
| mpmath | Hohe Rechengenauigkeit und Zeta-Nullstellen / high-precision arithmetic and zeta zeros | [mpmath](https://mpmath.org/) · [BSD-3-Clause](https://github.com/mpmath/mpmath/blob/master/LICENSE) |
| C++20 & GNU GMP 6.3.0 | Benchmarks in Phasen 2–4, Ganzzahlarithmetik und Primzahltests / benchmarks in phases 2–4, integer arithmetic, and primality tests | [ISO C++20](https://www.iso.org/standard/79358.html) · [GMP, LGPL v3 oder / or GPL v2](https://gmplib.org/) |
| Lean 4.33.1 & Mathlib | Formale Prüfung in Phase 16 / formal verification in phase 16 | [Lean 4.33.1](https://github.com/leanprover/lean4/releases/tag/v4.33.1) · [Lean Apache-2.0](https://github.com/leanprover/lean4/blob/v4.33.1/LICENSE) · [Mathlib Apache-2.0, Commit `0df444a`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/LICENSE) |
| Tulsyans ArithNet / Tulsyan’s ArithNet | Deskriptoren und Zählabfragen / descriptors and counting queries | [ArithDesc, Commit `b9ea3f1`](https://github.com/xennygrimmato/math/blob/b9ea3f16c0d40c8eccd657e14127c45ec111dd7a/lean/EthFollowup/ModP/ArithDesc.lean) · [ArithPackage](https://github.com/xennygrimmato/math/blob/b9ea3f16c0d40c8eccd657e14127c45ec111dd7a/lean-bridge-anthropic/bridge/EthFollowup/ModP/ArithPackage.lean) · [GRate](https://github.com/xennygrimmato/math/blob/b9ea3f16c0d40c8eccd657e14127c45ec111dd7a/lean-bridge-anthropic/bridge/EthFollowup/ModP/GRate.lean) · [MIT-Lizenz des Upstream-Projekts / upstream MIT license](https://github.com/xennygrimmato/math/blob/b9ea3f16c0d40c8eccd657e14127c45ec111dd7a/LICENSE) |
| Anthropic Formal Math | Lean-Implementierung des Zählverfahrens, auf dem ArithNet aufbaut / Lean implementation of the counting engine underlying ArithNet | [ETH-Formalization, Commit `16a5ce4`](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/README.md) · [Apache-2.0 und Drittanbieterhinweise / Apache-2.0 and third-party notices](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE) |
| OpenAI Codex | KI-Assistenz bei Forschungsnotizen, Code und formalen Prüfungen / AI assistance with research notes, code, and formal checks | [OpenAI Codex](https://openai.com/codex/) · [Bedingungen für Dienste / Service terms](https://openai.com/policies/service-terms/) |

## Projektlizenz / Project licensing

**Lizenzstatus / License status** · Offen / Pending. Für eine offene Veröffentlichung kommen **MIT** für eigenen Python-, C++- und Lean-Code und **CC BY 4.0** für eigene Forschungsnotizen, Beweistexte und Abbildungen infrage. Die Rechteinhaber legen den Geltungsbereich in einer Lizenzdatei fest. Die mathematischen Aussagen selbst sind frei. Bei übernommenem Code, Texten, Abbildungen und Datensammlungen gelten die jeweiligen Rechte und Lizenzbedingungen. [MIT-Lizenz](https://opensource.org/license/mit) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/deed.de) · [§ 2 UrhG](https://www.gesetze-im-internet.de/urhg/__2.html)

**English.** For an open release, **MIT** is an option for original Python, C++, and Lean code, and **CC BY 4.0** for original research notes, written proofs, and figures. The rights holders specify the files covered in a license file. The mathematical statements themselves are free to use. The original terms apply to reused code, text, figures, and datasets. [MIT License](https://opensource.org/license/mit) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) · [GitHub licensing guidance](https://docs.github.com/en/repositories/managing-your-repositorys-settings-and-features/customizing-your-repository/licensing-a-repository)

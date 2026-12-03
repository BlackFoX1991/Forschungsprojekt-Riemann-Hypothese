# Forschungsprojekt Riemann Hypothese

[Deutsch](#deutsch) · [English](#english)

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

[Mathematischer Hintergrund / Mathematical background · Clay Mathematics Institute](https://www.claymath.org/millennium/riemann-hypothesis/)

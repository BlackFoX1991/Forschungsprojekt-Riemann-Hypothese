# Primzahlen aus einem endlichen Zeta-Spektrum

Im ursprünglichen unkalibrierten Wahrscheinlichkeitsmodell bleibt mit 100 Zeta-Nullstellen der erste Siebkandidat die wahrscheinlichste nächste Primzahl. Eine anders gewichtete Summe ermöglicht eine exakte Primalitätsentscheidung über die explizite Formel. Für hinreichend große ganze $n$ reichen alle nichttrivialen Nullstellen bis zur Höhe $\pi n+2n^{2/3}$, um $n$ als prim oder zusammengesetzt zu klassifizieren. Der Dekoder verwendet auch die Realteile der Nullstellen und setzt die Riemannsche Vermutung nicht voraus.

## Endliche Rekonstruktion

Schreibe $\operatorname{sinc}(u)=\sin(u)/u$ mit dem Wert $1$ bei null und setze

$$
a=\pi n,\qquad b=n^{2/3},\qquad A=a+2b,\qquad L=\ln n.
$$

Sei $w$ die Wahrscheinlichkeitsdichte der Summe dreier unabhängiger Gleichverteilungen auf $[-a,a]$, $[-b,b]$ und $[-b,b]$. Die Stütze von $w$ ist $[-A,A]$. Für eine nichttriviale Nullstelle $\rho=\beta+i\gamma$ setze $\eta=1/2-\beta$. Dann gilt mit einer absoluten Fehlerkonstante

$$
\boxed{\displaystyle
1-2\pi\sqrt n
\sum_{|\gamma|\le A}
\cos((\gamma+i\eta)L)
\bigl(w(\gamma)+i\eta w'(\gamma)\bigr)
=\Lambda(n)+O\bigl(n^{-1/3}(\ln n)^2\bigr).
}
$$

Die Summe zählt Nullstellen mit Vielfachheit. Sie ist reell, weil konjugierte Nullstellen konjugierte Summanden liefern. Die Dichte lässt sich ohne arithmetische Daten auswerten. Mit der stetig differenzierbaren Verteilungsfunktion $F_b$ der Summe der beiden kleineren Gleichverteilungen gilt $w(t)=(F_b(t+a)-F_b(t-a))/(2a)$. Für $0\le t\le2b$ ist $F_b(t)=1-\tfrac12(1-t/(2b))^2$. Für negative Argumente gilt $F_b(-t)=1-F_b(t)$, und außerhalb von $[-2b,2b]$ ist $F_b$ konstant.

Bei einer Primzahl ist $\Lambda(n)=\ln n$. Bei einer echten Primzahlpotenz ist $\Lambda(n)\le\tfrac12\ln n$. Bei allen übrigen zusammengesetzten Zahlen verschwindet $\Lambda(n)$. Ein Vergleich des rekonstruierten Werts mit $\tfrac34\ln n$ entscheidet folglich für alle hinreichend großen $n$ eindeutig über die Primalität.

### Beitrag der Primzahlpotenzen

Verwende

$$
g(u)=e^{-u^2}\operatorname{sinc}(au)\operatorname{sinc}(bu)^2,
\qquad f(u)=g(u-L)+g(u+L).
$$

Die arithmetische Seite der geglätteten Rekonstruktion ist

$$
S_n=\sqrt n\sum_{m\ge2}\frac{\Lambda(m)}{\sqrt m}f(\ln m).
$$

Für $m=n$ ergibt der erste Summand in $f$ genau $\Lambda(n)$. Schreibe für den Rest in der Nähe $m=n+j$ mit $0<|j|\le n/2$. Aus $a\ln(1+j/n)=\pi j+O(j^2/n)$ und $a|\ln(1+j/n)|\gg |j|$ folgt mit $K=n/b$

$$
|g(\ln(1+j/n))|
\ll\min\{1/|j|,|j|/n\}\min\{1,K^2/j^2\}.
$$

Die Summe dieser Schranke über $j$ ist $O((K^2/n)(1+\ln n))$. Dazu summiert man über $1\le |j|\le K$, $K<|j|\le\sqrt n$ und $\sqrt n<|j|$. In diesem Bereich ist $\sqrt{n/m}\Lambda(m)\ll\ln n$. Der gewichtete Fehler beträgt somit $O(n^{-1/3}(\ln n)^2)$.

Außerhalb von $|m-n|\le n/2$ ist $|\ln(m/n)|$ durch eine positive Konstante nach unten beschränkt. Hier genügt $|g(\ln(m/n))|\ll e^{-(\ln(m/n))^2}/(ab^2)$. Dieselbe Schranke gilt für den reflektierten Term $g(\ln(mn))$ für alle $m\ge2$, weil $\ln(mn)\ge|\ln(m/n)|$ und $\ln(mn)\ge\ln4$. Zur Summation zerlege $m$ in dyadische Blöcke $2^j n\le m<2^{j+1}n$. Das Gesamtgewicht $\sum_m\sqrt{n/m}\Lambda(m)$ pro Block ist $O(n\,2^{j/2}(\ln n+|j|+1))$. Die Gauß-Dämpfung macht die Reihe über $j$ konvergent und liefert insgesamt $O(n\ln n/(ab^2))$. Damit ist $S_n=\Lambda(n)+O(n^{-1/3}(\ln n)^2)$.

### Explizite Formel und Spektralgewicht

Verwende die Fourier-Konvention $\widehat g(z)=\int_{\mathbb R}g(u)e^{izu}\,du$. Das Produkt der drei sinc-Funktionen ist die charakteristische Funktion von $w$. Daher

$$
\widehat g(z)=\sqrt\pi\int_{\mathbb R}w(s)e^{-(z-s)^2/4}\,ds,
\qquad h(z)=\widehat f(z)=2\cos(zL)\widehat g(z).
$$

Die Funktion $h$ ist gerade und ganz und fällt bei festem $n$ auf jedem horizontalen Streifen schnell ab. Die Guinand-Weil-Formel ergibt

$$
S_n=\frac{\sqrt n}{2}
\left(h(i/2)+h(-i/2)+\mathcal A(f)
-\sum_\rho h\bigl((\rho-1/2)/i\bigr)\right),
$$

wobei $\mathcal A(f)$ der Gamma-Term einschließlich des Faktors $-\ln\pi$ ist. Mit der Digammafunktion $\psi_\Gamma=\Gamma'/\Gamma$ lässt er sich in der Ortsvariablen schreiben als

$$
\mathcal A(f)=(\psi_\Gamma(1/4)-\ln\pi)f(0)
+\int_0^\infty \frac{2e^{-u/2}}{1-e^{-2u}}\bigl(f(0)-f(u)\bigr)\,du .
$$

Diese Form folgt durch Einsetzen der Integraldarstellung von $\Re\psi_\Gamma(1/4+it/2)-\psi_\Gamma(1/4)$ und Fourier-Inversion. [Guinand-Weil-Formel](https://www.icts.res.in/sites/default/files/seminar%20doc%20files/ICTS_India_V2.pdf#page=58)

Die Dichte $w$ ist auf $|s|\le a-2b$ konstant gleich $1/(2a)$. Deshalb gilt $\widehat g(i/2)=\pi/a+O(e^{-c n^2})$ mit einem absoluten $c>0$. Den Hauptterm erhält man durch Integrieren des komplex verschobenen Gaußkerns gegen diese Konstante auf der gesamten reellen Achse. Der Polterm in $S_n$ ist folglich $(n+1)\widehat g(i/2)=1+O(1/n)$.

Für $u\ge1$ ist das Integralgewicht im Gamma-Term beschränkt und integrierbar. Ferner gilt $\int_{\mathbb R}|g(u)|\,du\ll (1+\ln a)/a$, indem man im Bereich $|u|\ge1/a$ die Abschätzung $|\operatorname{sinc}(au)|\le1/(a|u|)$ einsetzt. Auf $0\le u\le1$ gleicht $|f(0)-f(u)|\le u\sup_{v\in[0,1]}|f'(v)|$ die Singularität des Integralgewichts bei null aus. Dort ist $|f'(u)|\ll(a+b+L+1)e^{-(L-1)^2}$, weil beide Gaußgipfel mindestens $L-1$ entfernt sind und die Ableitung von sinc beschränkt ist. So erhält man $\sqrt n\,\mathcal A(f)=O((\ln n)/\sqrt n)$.

Für $z=\gamma+i\eta$ mit $|\eta|\le1/2$ schreiben wir das Integral für $\widehat g(z)$ mit $s=\gamma+v$. Die Ableitung von $w$ hat Lipschitz-Konstante $O(1/(ab^2))$. Das folgt daraus, dass $w'$ die Differenz zweier verschobener Dreiecksdichten geteilt durch $2a$ ist. Entwickelt man $w(\gamma+v)$ bis zur ersten Ordnung in $v$, erhält man mit den ersten beiden Gaußmomenten

$$
\widehat g(\gamma+i\eta)
=2\pi\bigl(w(\gamma)+i\eta w'(\gamma)\bigr)+O(1/(ab^2)).
$$

Konkret ist die Abweichung von der linearen Entwicklung $O(v^2/(ab^2))$. Der komplexe Gaußkern hat Betrag $e^{\eta^2/4}e^{-v^2/4}$, sein normiertes nulltes Moment ist $1$ und sein normiertes erstes Moment $i\eta$. Die Abschätzung ist daher gleichmäßig in $\gamma$ und $\eta$.

Für den Fehler summieren wir zunächst nur bis $T=A+8\sqrt{\ln n}$. In diesem Bereich gibt es $O(n\ln n)$ Nullstellen. Der Faktor $\sqrt n\,|\cos((\gamma+i\eta)L)|$ ist höchstens $n$. Die Summe der Ersetzungsfehler ist damit $O(n^{-1/3}\ln n)$. Für $|\gamma|>T$ gilt bereits $|\widehat g(\gamma+i\eta)|\ll\exp(-(|\gamma|-A)^2/4)$. Die Riemann-von-Mangoldt-Zählformel liefert $O(\ln(t+2))$ Nullstellen pro Höhenintervall der Länge eins. Die so abgeschätzte Gesamtsumme oberhalb von $T$ ist $O(n^{-15}\ln n)$. Im ersetzten Ausdruck verschwinden $w$ und $w'$ bereits oberhalb von $A$. Zusammen mit der arithmetischen Seite folgt die Formel. [Nullstellenzählung](https://arxiv.org/abs/2107.06506)

### Numerische Kontrolle und Aufwand

[pim_phase8.py](pim_phase8.py) wertet sowohl die Guinand-Weil-Formel mit Gauß-Faltung als auch die vereinfachte Formel mit der kompakten Dichte aus. Beide klassifizierten die 45 ganzen Zahlen von 16 bis 60 richtig. Bei der vereinfachten Formel lag der größte absolute Fehler gegen $\Lambda(n)$ bei $0{,}1576$. Für die Version mit Gauß-Faltung wurde die arithmetische Seite unabhängig über Primzahlpotenzen ausgewertet. Die größte Differenz betrug $1{,}14\cdot10^{-11}$. Dieser Versuch verwendet die ersten 100 positiven Nullstellen, deren Realteil jeweils $1/2$ ist.

Die Nullstellenanzahl bis zur eingesetzten Höhe beträgt asymptotisch $(1/2+o(1))n\ln n$ auf der positiven Seite. Die Formel ist eine endliche Rekonstruktion mit absoluter Fehlergarantie. Die direkte Auswertung erfordert mehr Summanden als eine Prüfung mit Probedivision und belegt keinen Laufzeitvorteil. Die wissenschaftliche Neuheit der konkreten Gewichtung und Fehlerabschätzung bleibt zu prüfen. Elsayed untersucht einen verwandten, auf der Landau-Formel beruhenden Schätzer anhand empirischer Fehlerraten für Primzahlpotenzen. [Elsayed, Preprint zur Rekonstruktion aus endlicher Nullstellenhöhe](https://www.preprints.org/manuscript/202611.2672)

Für eine numerische Berechnung lässt sich der Einfluss von Eingabefehlern abschätzen. Werden alle Nullstellen bis $A+n^{-2}$ vollständig erfasst und ihre Koordinaten jeweils mit absolutem Fehler höchstens $n^{-2}$ eingesetzt, ändert sich die kompakte Formel um höchstens $O((\ln n)^2/n)$. Dazu zählt man auch außerhalb von $[-A,A]$ mit den dort verschwindenden Gewichten. Auf $|\eta|\le1/2+n^{-2}$ hat ein Summand einschließlich $\sqrt n$ bezüglich beider Koordinaten Lipschitz-Konstante $O(\ln n)$, denn $w=O(1/a)$, $w'=O(1/(ab))$ und $w'$ ist Lipschitz. Mit $O(n\ln n)$ Summanden ergibt sich die angegebene Schranke. Sie beschreibt den Effekt angenäherter Nullstellenkoordinaten. Die Rundung bei der Auswertung kann separat mit Intervallarithmetik kontrolliert werden.

## Wirkung der 100 Nullstellen im ursprünglichen Modell

Im [früheren Zeta-Experiment](../Chatverlauf.md#4-experimentelle-untersuchung) erhält eine Zahl $x$, die das Sieb bis $q$ überlebt, die geschätzte Trefferwahrscheinlichkeit $r(x)=A_q(x) B_N(x)$ mit

$$
A_q(x)=\frac1{D_q\ln x},\qquad B_N(x)=1-\frac2{\sqrt x}\sum_{k=1}^N\cos(\gamma_k\ln x),
\qquad D_q=\prod_{p\le q}(1-1/p).
$$

Für die geordneten Kandidaten $x_1,x_2,\ldots$ im Modell ist die Wahrscheinlichkeit für den ersten Treffer bei $x_j$ gleich $r(x_j)\prod_{i<j}(1-r(x_i))$. Setze $e=2N/\sqrt{x_1}$. Für $e<1$ gilt $r(x_1)\ge L_0=A_q(x_1)(1-e)$ und für alle Kandidaten $r(x_j)\le U_0=A_q(x_1)(1+e)$. Jeder spätere Kandidat hat somit höchstens die Wahrscheinlichkeit $U_0(1-L_0)$. Der erste Kandidat ist ein Maximierer, sobald $U_0(1-L_0)\le L_0$, äquivalent zu

$$
A_q(x_1)(1-e^2)\ge 2e .
$$

Für $q=97$, $N=100$ und $x_1=10^6$ sind die linke und rechte Seite ungefähr $0{,}57753$ und $0{,}4$. Ihr Verhältnis wächst für $x_1\ge10^6$, da es proportional zu $(\sqrt{x_1}-4N^2/\sqrt{x_1})/\ln x_1$ ist. Außerdem gilt $U_0<1$ auf diesem Bereich. Damit gewinnt hier immer der erste Siebkandidat, unabhängig von der konkreten Lage der 100 Nullstellen.

Die Variation von $B_N$ innerhalb einer einzelnen Lücke lässt sich separat abschätzen. Differenzieren ergibt für $x\ge p$

$$
|B'_N(x)|\le (N+2\sum_{k\le N}|\gamma_k|)\,p^{-3/2}.
$$

Beim Vergleich mit der eingefrorenen Variante $A_q(x)B_N(p)$ bleibt dieser bewiesene Fehler für den Multiplikator an einem Kandidaten $x$ höchstens die Schranke für $|B'_N|$ mal $x-p$. Die Messung berechnet den Log-Loss beider Varianten explizit, jeweils mit gleicher Kandidatenliste und derselben arithmetischen Funktion $A_q$.

Auf den 316.065 Lücken zwischen 5 und 10 Millionen verbessert die eingefrorene Korrektur den Log-Loss gegenüber dem Sieb um $2{,}37195\cdot10^{-5}$ pro Lücke. Die laufende Neuberechnung innerhalb einer Lücke verschlechtert ihn gegenüber der eingefrorenen Korrektur um $2{,}51\cdot10^{-9}$. In diesem Test stammt der beobachtete Gewinn aus der Änderung des Wahrscheinlichkeitsniveaus am Lückenanfang. Die Trefferquote bleibt bei $52{,}5076\,\%$.

Reproduzierbar mit `python -B Forschungsdateien/pim_phase8.py`. Das Skript benötigt NumPy, SciPy und mpmath.

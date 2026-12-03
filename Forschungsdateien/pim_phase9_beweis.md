# Spektrale Primzahlzählung in kurzen Intervallen

Die [punktweise Rekonstruktion](pim_phase8_beweis.md) lässt sich zu einer Intervallformel zusammenfassen. Für jedes ganzzahlige Teilintervall $I$ von $(X,X+\lfloor X^{3/5}\rfloor]$ ergibt sich die genaue Primzahlanzahl durch Rundung eines Ausdrucks aus Zeta-Nullstellen und einem Korrekturterm für höhere Primzahlpotenzen. Die Auswertung kann die Beiträge ganzer Blöcke pro Nullstelle zusammenfassen. Die mathematische Aussage gilt für hinreichend große $X$ und setzt die Riemannsche Vermutung nicht voraus.

## Intervallformel

Setze $H=\lfloor X^{3/5}\rfloor$, $a=\pi X$, $b=X^{7/8}$ und $A=2a+2b$. Sei $w$ die Faltung der Dichten von vier unabhängigen Gleichverteilungen, zweimal auf $[-a,a]$ und zweimal auf $[-b,b]$. Für $z=t+i\eta$ definiere

$$
W(z)=2\pi\bigl(w(t)+i\eta w'(t)\bigr),
\qquad T_I(z)=\sum_{n\in I}\frac{\sqrt n}{\ln n}\cos(z\ln n).
$$

Für nichttriviale Nullstellen $\rho=\beta+i\gamma$ der Zetafunktion sei $z_\rho=(\rho-1/2)/i$. Die Nullstellen werden mit Vielfachheit gezählt. Dann gilt gleichmäßig in $I$

$$
\boxed{\displaystyle
\#\{p\in I:p\text{ prim}\}=
\operatorname{round}\!\left(
  2W(i/2)T_I(i/2)
  -\sum_{|\gamma|\le A} W(z_\rho)T_I(z_\rho)
  -\sum_{\substack{p^k\in I\\p\ {\rm prim},\ k\ge2}}\frac1k
\right).
}
$$

Vor dem Runden beträgt der Fehler $O(X^{-3/40})$. Konjugierte Nullstellen liefern konjugierte Beiträge, sodass der Ausdruck reell ist.

## Abschätzung auf der arithmetischen Seite

Verwende mit $\operatorname{sinc}(u)=\sin(u)/u$ und $\operatorname{sinc}(0)=1$

$$
g(u)=e^{-u^2}\operatorname{sinc}^2(au)\operatorname{sinc}^2(bu),
\qquad
f_n(u)=g(u-\ln n)+g(u+\ln n).
$$

Die arithmetische Seite der expliziten Formel, normiert für die Primzahlzählung, ist

$$
\frac{\sqrt n}{\ln n}\sum_{m\ge2}\frac{\Lambda(m)}{\sqrt m}f_n(\ln m).
$$

Der zentrierte Beitrag bei $m=n$ ist genau $\Lambda(n)/\ln n$. Für $m=n+j$ mit $0<|j|\le X/2$ und $X<n\le X+H$ gilt

$$
a\ln(1+j/n)=\pi j+O\bigl((H|j|+j^2)/X\bigr),
\qquad
a|\ln(1+j/n)|\gg |j|.
$$

Setze $K=X/b=X^{1/8}$. Weil der Sinus bei $\pi j$ verschwindet und für alle reellen Argumente betragsmäßig höchstens eins ist, folgt

$$
|g(\ln(m/n))|\ll
\left(\min\{j^{-2},j^2/X^2\}+(H/X)^2\right)
\min\{1,K^2/j^2\}.
$$

Das Gewicht $\sqrt{n/m}\Lambda(m)/\ln n$ bleibt hier beschränkt. Die Summe des ersten Terms ist nach Zerlegung bei $K$ und $\sqrt X$ von der Ordnung $O(K^2/X^{3/2})$. Die Summe des zweiten Terms ist $O(H^2K/X^2)$.

Für $|m-n|>X/2$ ist $|\ln(m/n)|$ durch eine Konstante nach unten beschränkt. Die beiden Quadrate liefern die zusätzliche Schranke $O((a^2b^2)^{-1}e^{-(\ln(m/n))^2})$. Der reflektierte Term $g(\ln(mn))$ erfüllt dieselbe Schranke für alle $m\ge2$. In dyadischen Blöcken $[2^j n,2^{j+1}n)$ ist das Gesamtgewicht aus $\sqrt{n/m}\Lambda(m)/\ln n$ höchstens $O(X\,2^{j/2}(1+|j|))$. Die Gaußfunktion macht die Summe konvergent und ergibt $O(X/(a^2b^2))$. Für das ganze Intervall ist der Fehler der arithmetischen Seite damit höchstens

$$
O\left(HK^2/X^{3/2}+H^3K/X^2+HX/(a^2b^2)\right)=O(X^{-3/40}).
$$

## Abschneiden der Spektralsumme

Mit der Konvention $\widehat g(z)=\int_{\mathbb R}g(u)e^{izu}\,du$ gilt

$$
\widehat g(z)=\sqrt\pi\int_{\mathbb R} w(s)e^{-(z-s)^2/4}\,ds,
\qquad
\widehat f_n(z)=2\cos(z\ln n)\widehat g(z).
$$

Die Guinand-Weil-Formel liefert daraus die beiden Polterme, die Summe über die nichttrivialen Nullstellen und den Gamma-Term. Ihre Normierung ist dieselbe wie bei der punktweisen Rekonstruktion. Für die Ersetzung der Gaußfaltung verwenden wir die Schranke $\|w''\|_\infty\ll1/(a^2b)$. Die Faltung der beiden Gleichverteilungen auf $[-a,a]$ ist eine Dreiecksdichte. Ihre zweite Ableitung im Distributionssinn besteht aus drei Punktmassen mit Gesamtvariation $O(a^{-2})$. Faltet man diese mit der Dreiecksdichte der beiden übrigen Gleichverteilungen, deren Maximum $O(b^{-1})$ ist, folgt die Schranke. Wie in Phase 8 liefert die Taylorentwicklung mit den ersten beiden komplexen Gaußmomenten

$$
\widehat g(z)=W(z)+O(1/(a^2b)),\qquad |\Im z|\le1/2 .
$$

Bis $A+8\sqrt{\ln X}$ gibt es $O(X\ln X)$ Nullstellen. Der Faktor $\sqrt n\,|\cos(z\ln n)|/\ln n$ ist $O(X/\ln X)$. Der Gesamtfehler der Ersetzung ist daher $O(H/b)$, mit einem kleineren Fehler für die Polterme. Oberhalb dieser Höhe ist $\widehat g$ durch einen Gaußschwanz beschränkt, aus dem zusammen mit der Nullstellenzählformel ein Fehler $O(HX^{-15})$ folgt. Für die ersetzten Koeffizienten reicht der exakte Schnitt bei $A$, weil dort $w$ und $w'$ verschwinden. [Guinand-Weil-Formel](https://www.icts.res.in/sites/default/files/seminar%20doc%20files/ICTS_India_V2.pdf#page=58) · [Nullstellenzählung](https://arxiv.org/abs/2107.06506)

Der Gamma-Term kann hier weggelassen werden. In seiner Integraldarstellung aus Phase 8 liefern $f_n(0)$ und $0\le u\le1$ einen Fehler kleiner als jede feste negative Potenz von $X$. Für dieses Teilintervall benutzt man $|f_n(u)-f_n(0)|\le u\sup_{[0,1]}|f_n'|$ gegen die Singularität des Integralgewichts bei null. Auf $u\ge1$ ist das Integralgewicht $O(e^{-u/2})$. Für den bei $L=\ln n$ zentrierten Beitrag gilt

$$
\int_1^\infty e^{-u/2}|g(u-L)|\,du
\le e^{-L/2}\int_{\mathbb R} e^{-v/2}|g(v)|\,dv
\ll e^{-L/2}/a .
$$

Die letzte Schranke folgt aus dem Gaußfaktor und $\operatorname{sinc}^2(av)\le\min(1,(av)^{-2})$. Der bei $-L$ zentrierte Beitrag ist kleiner als jede feste negative Potenz von $X$. Nach Multiplikation mit $\sqrt n/\ln n$ und Summation ist der Gamma-Term $O(H/(a\ln X))$. Zusammen sind diese Spektralfehler kleiner als $O(X^{-3/40})$.

Schließlich ist $\Lambda(p^k)/\ln(p^k)=1/k$. Nach Abzug der Beiträge mit $k\ge2$ bleibt die ganzzahlige Primzahlanzahl bis auf $O(X^{-3/40})$. Das ergibt die Rundungsformel. Die höheren Potenzen erhält man durch ganzzahlige Wurzeln der Intervallgrenzen für $2\le k\le\lfloor\log_2(X+H)\rfloor$ und Primalitätsprüfung ihrer Basen. Je Exponent liegen höchstens $O(1+|I|/\sqrt X)$ solcher Basen im Bereich. Für die Aufwandsschranke kann man einen deterministischen Primalitätstest in Polynomialzeit für die Basen einsetzen. [Agrawal, Kayal und Saxena](https://annals.math.princeton.edu/2004/160-2/p12)

## Blockauswertung ohne Einzelwerte

Zerlege $I$ in Blöcke mit höchstens $\lfloor\sqrt X\rfloor$ Stellen. Ein Block beginne bei $m$ und habe Länge $h$. Schreibe $n=m+j$, $0\le j<h$, $y=j/h$, $s=hy/m$ und $r=e^{iz/m}$. Dann ist

$$
\frac{\sqrt n}{\ln n}e^{iz\ln n}
=
\frac{\sqrt m}{\ln m}e^{iz\ln m}\,r^j
\frac{(1+s)^{1/2}}{1+\ln(1+s)/\ln m}
\exp\bigl(iz(\ln(1+s)-s)\bigr).
$$

Der letzte Faktor einschließlich des Quotienten ist als Funktion von $y$ auf $|y|\le2$ analytisch und gleichmäßig beschränkt. Dort ist $|s|=O(X^{-1/2})$ und $|z|\,|\ln(1+s)-s|=O(1)$. Der Cauchy-Abschätzung zufolge lässt er sich auf $|y|\le1$ mit einem Taylorpolynom vom Grad $D=\lceil6\log_2 X\rceil$ bis auf $O(X^{-6})$ ersetzen. Dasselbe gilt mit $-z$ für den zweiten Exponentialterm des Kosinus.

Damit genügen die geometrischen Momente

$$
M_k(q)=\sum_{j=0}^{q-1}(j/h)^k r^j,\qquad 0\le k\le D .
$$

Für die Verkettung zweier Stücke gilt exakt

$$
M_k(q+t)
=M_k(q)+r^q\sum_{i=0}^{k}{k\choose i}(q/h)^{k-i}M_i(t).
$$

Durch binäre Verdopplung und Anhängen eines Einzelglieds lassen sich alle benötigten Momente in $O(D^2\ln(2h))$ Operationen berechnen. Die Rekursion benötigt keine Division durch $1-r$ und funktioniert auch bei $r=1$. Zusammen mit den Taylorpolynomen ergibt sich der ganze Blockbeitrag pro Nullstelle in einer Potenz von $\ln X$ vielen Operationen. Der Taylorfehler bleibt nach Summation über alle Stellen und Nullstellen kleiner als der Fehler der Rundungsformel.

Mit vollständig vorliegenden Nullstellendaten benötigt eine Intervallabfrage damit $\widetilde O(X(1+|I|/\sqrt X))$ Auswertungsaufwand, wobei die Tilde Faktoren polynomial in $\ln X$ unterdrückt. Eine Variante mit Intervallarithmetik kann die Rundungsreserve ausnutzen. Für die gewichtete Summe reichen vollständig erfasste Nullstellenkoordinaten bis zum Schnitt mit einer kleinen Reserve und absolutem Koordinatenfehler $O(X^{-4})$. Die Lipschitz-Konstante eines gewichteten Beitrags je Stelle ist $O(1)$, auch an der Stützgrenze. Für die Rekursion und Polynome genügt Arbeitspräzision polynomial in $\ln X$, da der Grad $O(\ln X)$ ist, die Momentrekursion $O(\ln X)$ Ebenen hat und ihre Multiplikatoren pro Ebene höchstens $X^{O(1)}$ betragen. Die Beschaffung und Zertifizierung der Nullstellenliste ist in dieser Aufwandsschranke nicht enthalten.

Die nächste Primzahl lässt sich mit Blöcken wachsender Zweierpotenz einkreisen und anschließend im ersten besetzten Block binär suchen. Für große $X$ ist wegen Baker, Harman und Pintz die nächste Primzahl im zulässigen Gesamtintervall. Bei einer tatsächlichen Lücke $G$ verlangt der Suchablauf nach Bereitstellung der Nullstellen $\widetilde O(X(1+G/\sqrt X))$ Aufwand. Im ungünstigsten Fall nach deren Schranke $G=O(X^{21/40})$ ergibt das $\widetilde O(X^{41/40})$. Die blockweise Auswertung verbessert den Aufwand gegenüber der punktweisen spektralen Rekonstruktion. Etablierte Verfahren wie die analytische Primzahlzählung von Lagarias und Odlyzko haben eine bessere asymptotische Schranke für diese Suchaufgabe. [Baker, Harman und Pintz](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf) · [Lagarias und Odlyzko](https://www-users.cse.umn.edu/~odlyzko/doc/arch/analytic.pi.of.x.pdf)

## Numerische Kontrolle

[pim_phase9.py](pim_phase9.py) prüft die Blocksumme gegen die direkte Summe der einzelnen Spektralwerte und die gerundeten Intervallzahlen gegen ein unabhängiges Eratosthenes-Sieb. Der Prototyp verwendet Gleitkommaarithmetik, Polynomgrad 24 und Tabellenwerte auf der kritischen Geraden. Er ist eine numerische Kontrolle der Herleitung. Der Beweis deckt auch komplexe $z_\rho$ ab. Die Momentrekursion wurde zusätzlich an synthetischen komplexen Frequenzen und bei $r$ nahe $1$ geprüft.

Mit Odlyzkos Nullstellenordinaten stimmten alle 286 abgefragten Intervallzahlen und alle sechs Ergebnisse der Nachfolgersuche. Der größte Fehler vor dem Runden war $0{,}2451$. Die größte beobachtete Abweichung zwischen direkter und blockweiser Spektralsumme war $6{,}83\cdot 10^{-13}$. Bei $X=384$ wurden 2.252 positive Nullstellen genutzt und 389 als Nachfolger bestimmt. [Odlyzkos Nullstellentabellen](https://www-users.cse.umn.edu/~odlyzko/zeta_tables/)

Der lokale Lauf ohne Nullstellendatei verwendet `python -B Forschungsdateien/pim_phase9.py`. Der größere Lauf verwendet `python -B Forschungsdateien/pim_phase9.py --zero-table zeros1` und liest die öffentlich verfügbaren Ordinaten im Textformat ein. Die wissenschaftliche Neuheit der Kombination aus kompaktem Spektrum und Blockauswertung bleibt zu prüfen.

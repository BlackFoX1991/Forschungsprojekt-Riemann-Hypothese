# Exakte Primzahlzählung mit Ramanujan-Summen und Tensor-Kontraktion

Für eine in Binärdarstellung gegebene Zahl $x$ mit $n=\operatorname{bitlen}(x)$ lässt sich $\pi(x)$ aus dem Tensor-Kontraktionssatz D.1 von OpenAI in deterministischer Zeit $2^{O(n/\sqrt{\ln(n+2)})}$ und mit polynomialem Speicher berechnen. Daraus folgt dieselbe Schranke für die kleinste Primzahl strikt oberhalb von $x$. Die Rechnung gilt deterministisch für jede Eingabe und für beliebige Intervallbreiten. Damit lässt sich auch für ein beliebiges Intervall $[A,B]$ die genaue Anzahl durch $\pi(B)-\pi(A-1)$ bestimmen. Der Beweis verwendet die veröffentlichte Fassung von Satz D.1 mit linearer Ringpräzision. Die dafür nötige lineare Multiplikationskodierung wird unten mit einer zweistufigen diskreten Fourier-Transformation hergeleitet. [OpenAI, Satz D.1](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-reduction.tex) · [Akshima et al., Satz 3](https://github.com/bochum-crypto/subexponential-ecdl/blob/main/subexponential-ecdl.pdf) · [Shunia, Sätze 2 und 3](https://hexagonmath.org/pdf/2610.00711v1#page=2)

## Eine gewichtete Summe mit wenigen Multiplikationsbedingungen

Setze

$$
J(x)=\sum_{2\le m\le x}\frac{\Lambda(m)}{\ln m}
    =\sum_{p^j\le x}\frac1j .
$$

Die Möbius-Identität $\Lambda(m)=\sum_{d\mid m}\mu(d)\ln(m/d)$ liefert eine Darstellung über Faktorisierungen $m=dv$. Den Beitrag $v=1$ kann man weglassen, weil $\ln 1=0$. Die Ramanujan-Summe bei Frequenz eins lautet

$$
\mu(d)=\sum_{\substack{1\le a\le d\\\gcd(a,d)=1}}\cos(2\pi a/d).
$$

Das folgt etwa durch Möbius-Inversion der Summe über alle $d$-ten Einheitswurzeln, oder durch $c_d(1)=\mu(d)$. Beide Identitäten gelten auch für $d=1$. [NIST DLMF, Gleichungen 27.5.5, 27.10.4 und 27.10.5](https://dlmf.nist.gov/27.10#E5) · [Möbius-Inversion für $\Lambda$](https://dlmf.nist.gov/27.5)

Die Bedingung $\gcd(a,d)=1$ wird durch die Existenz von $1\le b\le d$ und $k\ge0$ mit $ab=1+kd$ ausgedrückt. Die beiden Variablen sind für ein zulässiges $a$ eindeutig, weil $[1,d]$ genau einen Vertreter jeder Restklasse modulo $d$ enthält. Für $d=1$ sind $a=b=1$ und $k=0$. Damit ist

$$
J(x)=
\sum_{\substack{m=dv\le x,\ d\ge1,\ v\ge2\\
                 1\le a,b\le d,\ k\ge0,\ ab=1+kd}}
   \cos(2\pi a/d)\frac{\ln v}{\ln m}.
\tag{1}
$$

Es gibt höchstens $2^{3n}$ Summanden: $d,v,a$ sind durch $2^n$ beschränkt und $m,b,k$ eindeutig festgelegt.

## Polynomgewichte mit kontrolliertem Fehler

Die Parameter verwenden die obere Bitlänge $n$, auch wenn $J$ später bei kleineren Argumenten ausgewertet wird. Setze $P=16n$ und füge die eindeutigen ganzzahligen Variablen $R,U$ mit

$$
dR+U=2^P a,\qquad 0\le U<d
$$

hinzu. Dann gilt $R=\lfloor 2^P a/d\rfloor$, einschließlich $R=2^P$ bei $a=d=1$. Der Austausch von $a/d$ durch $R2^{-P}$ verursacht im Gewicht von (1) höchstens $2\pi\,2^{-P}$ Fehler.

Fixiere die Bitlängen $\ell_V$ und $\ell_M$ von $v$ und $m$. Es gibt höchstens $n^2$ solcher Gruppen $G$. Für eine Bitlänge $\ell\ge2$ sei $c_\ell=3\cdot 2^{\ell-2}$. Ein Wert $w$ dieser Bitlänge erfüllt $|w-c_\ell|\le c_\ell/3$. Setze $V_0=c_{\ell_V}$, $M_0=c_{\ell_M}$ und definiere die ganzzahligen Argumente $X_R=R$, $X_V=v-V_0$, $X_M=m-M_0$.

Das neue Gewicht ist das Produkt der drei Funktionen

$$
\cos(2\pi z),\qquad
\ln V_0+\ln(1+z),\qquad
\frac1{\ln M_0+\ln(1+z)}
$$

an den Argumenten $X_R/2^P$, $X_V/V_0$ und $X_M/M_0$. Für den Kosinus verwendet man Cauchys Abschätzung auf $|z|=2$, da $0\le X_R/2^P\le1$. Die beiden anderen Funktionen sind auf $|z|\le 1/2$ analytisch, da $|\ln(1+z)|\le\ln 2<\ln M_0$. Ihre Supremumsnormen auf diesem Kreis sind $O(n)$ beziehungsweise $O(1)$, und ihre Argumente haben Betrag höchstens $1/3$. Mit $K=64n$ liegt der Taylorfehler für jede Funktion nach Grad $K$ bei $O(n(2/3)^{K+1})$. Der Betrag der drei Fehler nach Multiplikation der approximierten Faktoren bleibt $O(n^2(2/3)^K)$.

Schreibe jedes Taylorpolynom als Polynom in seinem **ganzzahligen** Argument. Setze $B=64n(K+1)$. Runde seine Koeffizienten nach Multiplikation mit $2^B$ mit absolutem Fehler höchstens eins auf ganze Zahlen. So entstehen drei ganzzahlige Polynome $F_{G,R},F_{G,V},F_{G,M}$. Die Koeffizienten lassen sich mit polynomialem Zeit- und Speicheraufwand bis zur nötigen Genauigkeit bestimmen. Für den Logarithmus reicht die Potenzreihe für $\ln y$ in $(y-1)/(y+1)$ nach binärer Skalierung von $y$ auf $[1,2]$. Die Kreiszahl erhält man über Machins Arkustangensformel mit geometrisch konvergierenden Reihen. Die Kosinuskoeffizienten ergeben sich aus den Potenzen von $2\pi$, Fakultäten und alternierenden Vorzeichen. Für die reziproke Logarithmusreihe genügt formale Division mit einem konstanten Term von mindestens $\ln 3$. Die Koeffizienten der reziproken Reihe sind bei einer Änderung des konstanten Terms um $\delta$ höchstens um $O(2^K|\delta|)$ verändert. Das folgt aus der Differenz der beiden Reziproken auf $|z|=1/2$ und der Cauchy-Abschätzung. Eine entsprechende Abschätzung auf $|z|=2$ genügt für den Kosinus. Daher reichen $B+O(K+n)$ Bits für die transzendenten Konstanten. Nach deren Approximation können die Koeffizienten mit exakten Brüchen polynomialer Bitlänge erzeugt werden. Für die reziproke Reihe genügt die endliche geometrische Entwicklung um den konstanten Term. Die Rundung der skalierten Koeffizienten hat damit Fehler höchstens eins.

Da $X_R\le 2^P$ und $|X_V|,|X_M|<2^n$, beträgt der Rundungsfehler eines eingesetzten, durch $2^B$ skalierten Polynoms höchstens $(K+1)2^{PK-B}$. Setze $F_G(X_R,X_V,X_M)=F_{G,R}(X_R)F_{G,V}(X_V)F_{G,M}(X_M)$. Die drei Taylorfehler, der Quotientenfehler und die Koeffizientenrundung liefern für hinreichend großes $n$ zusammen

$$
\left|\,2^{-3B} F_G(X_R,X_V,X_M)
        -\cos(2\pi a/d)\frac{\ln v}{\ln m}\,\right|
<2^{-12n}.
\tag{2}
$$

Der wahre Gewichtsbeitrag liegt zwischen $-1$ und $1$. Daher hat die Summe $S(x)$ der ganzzahligen $F_G$ über alle Zeugen und Gruppen den Betrag höchstens $2^{3B+3n+1}$. Aus (2) folgt $|2^{-3B}S(x)-J(x)|<2^{-9n}$.

## Exakte Auswertung der Polynomsummen

Wähle verschiedene Primmoduln $q$ mit Produkt größer als $2^{3B+3n+2}$. Dafür genügen nach dem Primzahlsatz die Primzahlen bis zu einer Grenze $O(B+n)=O(n^2)$. Man kann diese Grenze durch Verdopplung erhöhen, bis die Produktbedingung erfüllt ist. Modulo jedem $q$ und für jede Gruppe $G$ ergänze die Zeugenbedingungen durch

$$
w_j=qQ_j+r_j,\qquad 0\le r_j<q,\qquad (w_R,w_V,w_M)=(R,v,m).
$$

Die neuen Quotienten und Reste sind eindeutig. Ein Tensor, der nur die $O(\ln n)$ Bits der drei Reste sieht, gibt den nichtnegativen Rest von $F_G(r_R,r_V-V_0,r_M-M_0)$ modulo $q$ aus. Dieser Wert stimmt modulo $q$ mit $F_G(X_R,X_V,X_M)$ überein. Der Tensor kann die Polynome modulo $q$ mit polynomialem Aufwand auswerten. Ein zulässiger Zeuge liefert daher einen Beitrag zwischen $0$ und $q-1$.

Jedes übrige Wort hat $O(n)$ Bits. Die Gleichungen $dv=m$, $ab=1+kd$, $dR+U=2^P a$ und die drei Restzerlegungen bestehen aus einer konstanten Zahl von Multiplikationen und Additionen. Mit der unten hergeleiteten linearen Kodierung der Multiplikation hat das Netz $O(n)$ Kanten und maximalen Grad $O(n^{3/4})$. Die Bitlängenvorgabe fixiert das höchste Bit jedes betroffenen Wortes. Wortvergleiche, Additionen, Verdrahtung von Schnittstellen und Kopien lassen sich mit linearen Ketten von Gattern konstanten Grades ausführen. Die Übertragsbits und die Hilfsvariablen der Multiplikationsnetze sind eindeutig. Nach Unterteilung jeder Kante mit einem Gleichheitsknoten ist das Netz bipartit und behält seine Größe bis auf einen konstanten Faktor. Man kann bei Bedarf mindestens $n$ Kanten durch eindeutig festgelegte Bits sicherstellen. [Akshima et al., Satz 3, in der Form von Shunia, Satz 3](https://hexagonmath.org/pdf/2610.00711v1#page=2)

Kontrahiere über $\mathbb Z/2^\nu\mathbb Z$ mit $\nu=3n+\lceil\log_2 q\rceil+2$. Die Gesamtsumme in einer Gruppe ist höchstens $2^{3n}(q-1)$ und wird als nichtnegativer Rest deshalb exakt wiedergewonnen. Das gilt auch wenn $q$ ungerade ist, weil die Einträge als gewöhnliche nichtnegative ganze Zahlen angehoben wurden und das Resultat erst danach modulo $q$ ausgewertet wird. Die Präzision $\nu$ ist linear in der Kantenzahl. Satz D.1 ergibt $2^{O(n/\sqrt{\ln n})}$ Zeit und polynomialen Speicher je Kontraktion. [OpenAI, Satz D.1 mit Trunkierungsordnung eins](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-reduction.tex)

Die Reduktion modulo $q$ und Summation über alle Gruppen ergibt $S(x)\bmod q$. Der chinesische Restsatz liefert $S(x)$ als eindeutigen ganzen Vertreter im symmetrischen Intervall um null, weil das Produkt der Primmoduln den doppelten Betragsbound übersteigt. Die Zahl der Primmoduln und der Gruppen ist polynomial in $n$. Der Laufzeitexponent bleibt $O(n/\sqrt{\ln n})$. Die Gruppen können nacheinander erzeugt und verarbeitet werden.

## Lineares Tensornetz für Multiplikation

Für die Relation $xy=z$ bei zwei $w$-Bit-Eingaben benötigt man $O(w)$ Kanten, maximalen Grad $O(w^{3/4})$ und genau eine interne Belegung je zulässigen Ein- und Ausgabewörtern. Die folgende Konstruktion verwendet wie Akshima et al. eine zweistufige Fourier-Zerlegung. [Akshima et al.](https://github.com/bochum-crypto/subexponential-ecdl/blob/main/subexponential-ecdl.pdf) · [Shunia, Satz 3](https://hexagonmath.org/pdf/2610.00711v1#page=2)

Wähle $b=\lceil\sqrt w\rceil$, benutze $r=\lceil w/b\rceil$ Stellen zur Basis $2^b$ und ergänze jede Eingabe auf die kleinste Zweierpotenz $L\ge2r$ von Stellen mit Nullen. Wähle $H$ als kleinstes Vielfaches von $L/2$ mit $H\ge2b+\log_2 L+1$. Damit sind $L,H=\Theta(\sqrt w)$. Für die lokale Faltung arbeitet man im Ring $\mathbb Z/(2^H+1)\mathbb Z$ und kodiert jeden Rest kanonisch mit $H+1$ Bits. Die Wurzel $\omega=2^{2H/L}$ erfüllt $\omega^L=1$ und $\omega^{L/2}=-1$. Für jedes $0<j<L$ setze $u=L/2^{v_2(j)+1}$. Dann ist $\omega^{ju}=-1$. Verschiebung um $u$ ändert daher das Vorzeichen der Summe $\sum_i\omega^{ij}$. Da zwei im Ring invertierbar ist, ist die Summe null. Die inverse Transformation benutzt folglich $\omega^{-1}$ und den Faktor $L^{-1}$.

Schreibe $L=L_1L_2$ mit Zweierpotenzen $L_1,L_2=O(\sqrt L)$. Für einen Eingabevektor $a$ und Indizes $0\le j_1,k_1<L_1$, $0\le j_2,k_2<L_2$ lautet die zweistufige Transformation

$$
A_{j_1,k_2}=\sum_{j_2=0}^{L_2-1}a_{j_1+L_1j_2}(\omega^{L_1})^{j_2 k_2},
\qquad
\widehat a_{k_2+L_2k_1}
=\sum_{j_1=0}^{L_1-1}A_{j_1,k_2}\,\omega^{j_1k_2}(\omega^{L_2})^{j_1k_1}.
$$

In der ersten Stufe gibt es einen Knoten je $j_1$, in der zweiten einen je $k_2$. Jeder Knoten prüft die gesamte lokale Transformation in polynomialer Zeit. Sein Grad ist höchstens $2\max(L_1,L_2)(H+1)=O(w^{3/4})$. Je Stufe gibt es $O(L(H+1))=O(w)$ Kanten. Zwei Vorwärtstransformationen, die gliedweise Multiplikation und eine Rücktransformation liefern die zyklische Faltung. Wegen $L\ge 2r$ deckt sie sich mit der gewöhnlichen Ziffernfaltung. Ihre Koeffizienten sind kleiner als $L2^{2b}<2^H$ und lassen sich ohne Mehrdeutigkeit als gewöhnliche nichtnegative ganze Zahlen lesen.

Je Stelle prüft ein Knoten, dass Faltungskoeffizient plus eingehender Übertrag sich aus der passenden Produktziffer und $2^b$ mal ausgehendem Übertrag zusammensetzt. Die Übertragsfolge beginnt bei null und bleibt unter $2^H$. Am Ende ist der Übertrag null, da das Produkt in die $L$ Stellen passt. Die Produktziffern oberhalb der $2w$-Bit-Ausgabe sind null. Kanonische Repräsentanten, die deterministischen Transformationen und die Übertragsfolge machen sämtliche inneren Belegungen eindeutig. Die Übertragskette braucht $O(L(H+b))=O(w)$ Kanten. Der Ring dieser Fourier-Rechnung wird ausschließlich innerhalb der lokalen Prüfungen verwendet. Ihre Ausgabe als Tensorwert ist null oder eins und liegt damit im Auswertungsring von Satz D.1.

## Exakte Primzahlanzahl und Primzahlnachfolger

Für $x\ge2$ gilt die endliche Inversion

$$
\pi(x)=\sum_{j=1}^{\lfloor\log_2 x\rfloor}
        \frac{\mu(j)}{j}\,J\bigl(\lfloor x^{1/j}\rfloor\bigr).
$$

Ein Primzahlwert $p^k\le x$ erhält rechts das Gewicht $k^{-1}\sum_{j\mid k}\mu(j)$. Dieses ist bei $k=1$ gleich eins und sonst null. Die ganzzahligen Wurzeln bestimmt man durch Binärsuche und ganzzahlige Potenzierung. Die Werte $\mu(j)$ für $j\le n$ liefert ein kleines Sieb. Berechnet man sämtliche $J$ mit der gemeinsamen Genauigkeit $2^{-9n}$ und fasst sie mit rationaler Arithmetik zusammen, bleibt der Gesamtfehler unter $n 2^{-9n}<1/2$. Rundung ergibt $\pi(x)$ exakt. Kleine Bitlängen, bevor die Abschätzungen gelten, können durch eine direkte exakte Auswertung abgedeckt werden.

Für $x<2$ ist die nächste Primzahl zwei. Für den Primzahlnachfolger von $x\ge2$ bestimmt man $\pi(x)$ und sucht in $[x+1,2x]$ die kleinste Zahl $y$ mit $\pi(y)>\pi(x)$. Bertrands Postulat garantiert deren Existenz. Die binäre Suche benötigt $O(n)$ Auswertungen, bei denen die Bitlänge höchstens um eins wächst. Damit bleiben die Zeit $2^{O(n/\sqrt{\ln(n+2)})}$ und der polynomiale Speicher erhalten. In der Größenvariablen $x$ ist die Zeit $x^{o(1)}$. Lagarias und Odlyzkos analytische Primzahlzählung gibt eine Schranke von $O(x^{1/2+\varepsilon})$ bei ihrer schnellsten Speichereinstellung. Der Vergleich betrifft die asymptotischen Schranken der Verfahren. [Lagarias und Odlyzko](https://websites.umich.edu/lagarias/doc/compute.pdf)

## Endliche Kontrolle und Prüfstatus

[pim_phase14.py](pim_phase14.py) kontrolliert die Fourier-Multiplikation, die Inversenbedingung aus (1), die Polynomapproximation, die Auswertung über gewöhnliche Primreste und das Runden nach der endlichen Inversion. Für kleine Eingaben führt das Skript die Summation durch direkte Aufzählung der Zeugen aus und vergleicht mit einem unabhängigen Eratosthenes-Sieb. Die Kontrolle umfasst 336 ganzzahlige Fourier-Multiplikationen, 2.080 Inversenbedingungen, 3.234 gewichtete Zeugen, 128 exakte Primzahlzählungen und 63 exakte Nachfolger. Der vorzeichenbehaftete ganzzahlige Zähler für $x=32$ wird aus 409 Primresten exakt rekonstruiert. Zur Reproduktion dient `python -B Forschungsdateien/pim_phase14.py`. Der Satz über die schnelle Auswertung stützt sich auf die mathematische Reduktion auf Satz D.1. Die veröffentlichte Lean-Umfangsbeschreibung dokumentiert einen schwächeren Satz für CNF-Zählung. Die hier verwendete allgemeine gewichtete Kontraktion stammt aus Anhang D des Manuskripts. Für die neue Reduktion stehen die unabhängige Prüfung und die Ausführung mit der schnellen Kontraktion aus. [Umfang der OpenAI-Lean-Formalisierung](https://github.com/openai/math/blob/main/lean/docs/378.md) 

Eine zweite Herleitung über feste Restetripel benutzt Tulsyans ungewichteten ArithNet-Zähler und erreicht dieselbe Zeitschranke. Die exakte Intervallarithmetik dafür steht in der [Fortsetzung in Phase 15](pim_phase15_beweis.md).

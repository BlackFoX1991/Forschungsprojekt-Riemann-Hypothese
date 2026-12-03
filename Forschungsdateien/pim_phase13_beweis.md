# Primzahlzählung mit wachsenden Zählmoduln

Sei $I=[A,B]$ mit $1\le A\le B<2^n$ und $n\ge2$. Die ganzzahlige Primzahlanzahl in $I$ sei $s(I)$. Für festes rationales $0<\sigma<1/2$ setze $\lambda=\lceil\log_2 n\rceil$ und

$$
Q=2^{\lfloor\lambda^\sigma\rfloor},\qquad
D=\prod_{\substack{q\le Q\\q\ \text{prim}}}q .
$$

Dann lässt sich der Rest $s(I)\bmod D$ gleichmäßig deterministisch in Zeit $2^{O_\sigma(n/(\ln n)^{1/2-\sigma})}$ und mit polynomialem Speicher in $n$ berechnen. Dieselbe Aussage gilt für Primzahlen in $I$ mit zusätzlicher Bedingung $m\equiv a\bmod h$, wenn $h$ und $a$ höchstens $O(n)$ Bits haben. Die Laufzeitaussage setzt OpenAIs publizierten Satz zur Tensor-Kontraktion und die lineare Multiplikationskodierung von Akshima et al. voraus. [OpenAI, Satz D.1](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-reduction.tex) · [Akshima et al., Satz 3](https://github.com/bochum-crypto/subexponential-ecdl/blob/main/subexponential-ecdl.pdf) · [Shunia, Sätze 2 und 3](https://hexagonmath.org/pdf/2610.00711v1#page=2)

Der Zählrest hat Platz für $\log_2 D=\Theta(Q)$ Bits. Zum Vergleich liefert [Phase 12](pim_phase12_beweis.md) bei der direkten Tupelkonstruktion $O(\log\log n)$ niedrige Bits. Der größere Modul ergibt sich aus kleinen Produktnetzen für viele verschiedene Primmoduln und anschließender chinesischer Restrekonstruktion.

## Zählung modulo einem Primmodul

Für $r\ge1$ sei $\tau_r(m)$ die Anzahl der geordneten Faktorisierungen $m=u_1\cdots u_r$ in positive Faktoren, einschließlich $u_j=1$. Bei quadratfreiem $m$ gilt $\tau_r(m)=r^{\omega(m)}$, da jeder Primfaktor unabhängig einem der $r$ Plätze zugeordnet wird.

Für $K\ge2$ definiere $W_{K,0}(m)=1$ und

$$
W_{K,j+1}(m)=\sum_{d^2\mid m}\tau_{K-1}(d)W_{K,j}(d).
$$

Für $m<2^{2^j}$ gilt $W_{K,j}(m)\equiv\mathbf1_{m\ {\rm quadratfrei}}\pmod K$. Der Anfang erfasst $m=1$. Im Induktionsschritt ist $d<2^{2^j}$. Nach Induktion tragen modulo $K$ nur quadratfreie $d$ bei. Deren Gewicht $\tau_{K-1}(d)=(K-1)^{\omega(d)}$ ist kongruent zu $\mu(d)$. Somit ist die Summe kongruent zu $\sum_{d^2\mid m}\mu(d)$, dem Indikator für Quadratfreiheit. Diese Rekursion ist Tulsyans Zählidentität für allgemeine Moduln. [Tulsyan, Bemerkung 6.3](https://hexagonmath.org/pdf/2611.00116v1#page=7)

Wähle $L=\lceil\log_2 n\rceil$ und für einen Primmodul $q$ setze $K=q^2$. Ist $m$ quadratfrei, so ist $\tau_q(m)\,W_{q^2,L}(m)\equiv q^{\omega(m)}\pmod{q^2}$. Für jedes mögliche $m$ erhält man damit den Beitrag $1$ bei $m=1$, $q$ bei Primzahlen und $0$ bei allen übrigen Werten. Schreibe $J$ für die zugelassenen Zahlen in $I$ mit oder ohne Restklassenfilter. Dann gilt

$$
Z_q=\sum_{m\in J}\tau_q(m)W_{q^2,L}(m)
\equiv \mathbf1_{1\in J} + q\,\#\{m\in J:m\ {\rm prim}\}\pmod{q^2}.
$$

Bei der Auswertung zieht man $\mathbf1_{1\in J}$ vor der Reduktion modulo $q^2$ ab, wählt den nichtnegativen Rest und teilt ihn durch $q$. Das ergibt den nichtnegativen Zählrest modulo $q$.

## Produktnetze mit vorgegebenen Bitlängen

Die Zeugen für $Z_q$ bestehen aus $m=d_0\in J$, einer geordneten $q$-Faktorisierung von $m$ und einer Kette $d_i^2v_i=d_{i-1}$ für $1\le i\le L$. Jedes $d_i$ besitzt zudem eine geordnete $(q^2-1)$-Faktorisierung. Alle Faktoren und Kettenvariablen sind positiv. Die Kettenbedingung erzwingt $d_i<2^{n/2^i}$. Es genügen deshalb $N_i=\lceil n/2^i\rceil$ Bits für $d_i$, mit $N_0=n$ und $\sum_{i=0}^L N_i=O(n)$.

Für eine $r$-Faktorisierung des Produkts an Stufe $i$ sei $c_\ell$ die Zahl der Faktoren mit Bitlänge $\ell\ge2$. Die übrigen Faktoren sind eins. Das Profil erfüllt

$$
k=\sum_{\ell\ge2}c_\ell\le r,\qquad
\sum_{\ell\ge2}(\ell-1)c_\ell<N_i .
$$

Für jedes Profil werden nur die $k$ Faktoren größer als eins als Blätter dargestellt, gruppiert nach Bitlänge. Innerhalb jeder Gruppe behalten die Faktoren ihre Reihenfolge. Jede Belegung dieses Netzes steht für genau
$\binom{r}{k}\binom{k}{c_2,c_3,\ldots}$ geordnete $r$-Tupel. Der erste Faktor wählt die Plätze der Nicht-Einsen. Der zweite verteilt die Gruppen auf diese Plätze. Die Reihenfolge der zugeordneten Faktoren innerhalb einer Gruppe ist vorgegeben. Man kann die Profilzahl außerhalb des Netzes mit diesem ganzzahligen Faktor multiplizieren.

Die Zahl der Profile einer Stufe ist höchstens $\sum_{u<N_i}p(u)$, wobei $p(u)$ die Zahl der Partitionen von $u$ ist. Diese Summe ist $\exp(O(\sqrt{N_i}))$. Dazu setze $t=N_i^{-1/2}$ und multipliziere die erzeugende Funktion $\prod_{j\ge1}(1-e^{-jt})^{-1}$ mit $e^{N_it}$. Der Logarithmus des Produkts ist $\sum_{j\ge1}1/[j(e^{jt}-1)]\le t^{-1}\sum_{j\ge1}j^{-2}$. Über alle Stufen ist die Zahl der Profilkombinationen damit $\exp(O(\sum_i\sqrt{N_i}))=\exp(O(\sqrt n))$. Die Profile können über ihre Multiplizitäten mit polynomialem Aufwand pro Profil und polynomialem Speicher erzeugt werden.

Zu einem festen Profil bildet man einen balancierten binären Produktbaum. An einem Knoten genügt eine Wortbreite gleich der Summe der Blattbreiten in seinem Teilbaum. Man kann damit beide Operanden auf die größere der zwei Eingabebreiten auffüllen und am Ausgang die zusätzlichen höheren Bits auf null festlegen. Die lineare Multiplikationskodierung zählt dann jeden zulässigen Übergang einmal. Die Summe der Blattbreiten ist $\sum_{\ell\ge2}\ell c_\ell<2N_i$. Pro Baumebene ist die Summe der Teilbaumgrößen in Bits daher höchstens $2N_i$. Somit kostet der Baum $O(N_i\log(k+1))$ Kanten. Für $k=0$ fixiert man das Produkt auf eins und für $k=1$ identifiziert man Faktor und Produkt. Die exakte Bitlänge eines Blatts wird durch dessen gesetztes höchstes Bit erzwungen.

Auch $d_i^2v_i=d_{i-1}$ besteht aus zwei Multiplikationsnetzen und Gleichheitsbedingungen. Für $v_i$ genügen $N_{i-1}$ Bits. Die Knotengrade der Multiplikationsnetze überschreiten $O(n^{3/4})$ nicht. Wortgleichheit, Ineinanderstecken von Schnittstellen, die Kopie von $d_i$ zum Quadrieren und feste Eingabebits lassen sich mit bitweisen Gleichheits- und Kopierknoten konstanten Grades kodieren. Die Intervallgrenzen prüft eine Kette von Vergleichsgattern mit konstantem Grad und $O(n)$ Kanten. Ein Restklassenfilter ergänzt $m=hu+a$ nach Normierung $0\le a<h$. Der Quotient $u$ ist eindeutig und darf null sein. Multiplikation und Addition sowie die Prüfung von $A\le m\le B$ brauchen zusammen $O(n)$ weitere Kanten. Alle zusätzlichen Belegungen sind durch die Zeugen eindeutig bestimmt.

Einschließlich der Profilvorgaben hat das Netz $O(n\log(q+1))$ Kanten. Bei Bedarf kann man es mit eindeutig festgelegten Bits auf mindestens $n$ Kanten ergänzen. Damit liegt der maximale Grad $O(n^{3/4})$ unter der Schranke von Satz D.1. Eine Unterteilung aller Kanten mit Gleichheitsknoten macht das Netz bei Bedarf bipartit. Für ein Netz mit $s$ Kanten liegt jede Belegungszahl zwischen $0$ und $2^s$. Im Ring $\mathbb Z/2^{s+1}\mathbb Z$ erhält man deshalb die genaue Zahl als nichtnegativen Rest. Nach Multiplikation mit den Faktoren der jeweiligen Profile summiert man alle Kontraktionen modulo $q^2$. So erhält man $Z_q\bmod q^2$. Die Profilfaktoren sind polynomial berechenbar, da $k<N_i$ gilt und die Binomialkoeffizienten mit höchstens $k$ Faktoren im Zähler ausgewertet werden. [Multiplikationsnetz und exakte Kontraktion](https://hexagonmath.org/pdf/2610.00711v1#page=2)

## Laufzeit und exakte Rekonstruktion

Für einen Primmodul $q\le Q$ liefert die Kontraktion zusammen mit der Profilaufzählung die Zeitschranke

$$
2^{O\left(n\log(q+1)/\sqrt{\ln n}+\sqrt n\right)} .
$$

Für die gewählte Grenze $Q$ ist der Exponent $O_\sigma(n/(\ln n)^{1/2-\sigma})$. Alle Netzaufbauten und Kontraktionen können nacheinander ausgeführt werden. Die Zahl der Primmoduln ist höchstens $Q$. Primzahlsieb bis $Q$ und chinesische Restrekonstruktion benötigen $n^{O(1)}$ Zeit und Speicher. Der Primzahlsatz liefert $\ln D=\sum_{q\le Q}\ln q=(1+o(1))Q$.

Die allgemeine Aufwandsschranke gilt für ganzzahlige Grenzen $Q$ mit $\ln Q=o(\sqrt{\ln n})$. Beispielsweise kann man $\ell=\lceil\log_2(\lambda+1)\rceil$ und $Q=2^{\lfloor\sqrt{\lambda}/\ell\rfloor}$ wählen. Damit erhält man in Zeit $2^{O(n/\ln\ln n)}$ einen Modul für $\exp(\Theta(\sqrt{\ln n}/\ln\ln n))$ Bits.

Liegt für $J$ eine bewiesene Obergrenze $T<D$ vor, ist der Zählrest bereits die genaue Anzahl. Für das kleinste Element genügt dann eine Binärsuche mit höchstens $n$ Präfixabfragen. Der Rest null tritt auch bei nichtleeren Primzahlintervallen auf. Sobald es im Eingabebereich mindestens $D$ Primzahlen gibt, liefert ein Intervall aus genau $D$ aufeinanderfolgenden Primzahlen und den Zahlen dazwischen dieses Beispiel. Für die hier gewählten Moduln gilt $D=2^{n^{o(1)}}$, während $\pi(2^n-1)=\Theta(2^n/n)$. Soll der chinesische Restsatz bereits unter der universellen Schranke $s(I)\le B-A+1$ die genaue Anzahl erzwingen, muss $D>B-A+1$ gelten. Für Breite der Größenordnung $2^n$ braucht dieser Ansatz daher $Q=\Omega(n)$. Dafür liefert die obige Netzrechnung keine subexponentielle Laufzeit. Die separat bewiesene Untergrenze für binäre Produktbäume erklärt, warum allein eine andere Baumform die Kosten vieler vergleichbar großer Faktoren nicht senkt. [Tulsyan, Satz 6.2](https://hexagonmath.org/pdf/2611.00116v1#page=6)

## Endliche Kontrolle

[pim_phase13.py](pim_phase13.py) wertet die ganzzahlige Kettenrekursion über Faktorisierungsanzahlen aus. Das Skript vergleicht die Reste mit einem unabhängigen Sieb, prüft zusätzlich die Multiplizität der Bitlängenprofile durch Aufzählung kleiner Faktorisierungen und rekonstruiert über chinesische Reste. Die Kontrolle umfasst 512.160 Primzahlzählreste, 102.432 Intervallzählungen nach chinesischer Restrekonstruktion und 96 Fälle zur Profilzerlegung. Ausführbar aus dem Projektverzeichnis mit `python -B Forschungsdateien/pim_phase13.py`. Die Laufzeitanalyse beruht auf der beschriebenen Reduktion. Der numerische Test verwendet eine endliche Referenzauswertung der Identitäten.

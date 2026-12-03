# Deterministische Primzahlzählung mit mehreren Bits und beschränkter Anzahl

Die [randomisierte Nachfolgersuche aus Phase 11](pim_phase11_beweis.md) verwendet gefilterte Parität. Für die deterministische Suche ergeben sich zwei weitere Möglichkeiten. Gemeinsame arithmetische Zeugen liefern mehrere niedrige Bits der Primzahlanzahl in einem beliebigen Intervall. Liegt eine bewiesene Obergrenze $T$ für die Anzahl vor, lässt sich sogar die vollständige Primzahlmenge deterministisch aus gefilterten Zählresten rekonstruieren. Die Laufzeitaussagen verwenden dasselbe externe Zählnetz wie Phase 11.

## Mehrere Bits durch gemeinsame arithmetische Zeugen

Sei $I=[A,B]$ ein ganzzahliges Intervall, $n=\operatorname{bitlen}(B)$ und $s$ die Anzahl seiner Primzahlen. Ein zusätzlicher Filter darf das Intervall etwa auf eine Restklasse einschränken. Sei $w(m)=\tau_<(m)C_L(m)$ das Zeugen­gewicht aus Phase 11 mit $L=\lceil\log_2 n\rceil$. Die Parität von $w(m)$ entspricht dem Primzahlindikator.

Für eine ganze Zahl $r\ge1$ kopiere die Zeugenbeschreibung $r$-mal und verlange für deren Zielzahlen $m_1<\cdots<m_r$. In jeder Kopie gelten dieselben Intervallgrenzen und gegebenenfalls derselbe Filter. Die Zahl der Belegungen ist

$$
Z_r=\sum_{\substack{m_1<\cdots<m_r\\m_i\in I,\ m_i\text{ gewählt}}}
             \prod_{i=1}^r w(m_i)
\equiv {s\choose r}\pmod2 ,
$$

wobei $s$ beim Einsatz eines Filters dessen Primzahlanzahl bedeutet. Die strikte Ordnung zählt jede Teilmenge einmal, und die Zeugen in den Kopien sind bei gegebenen Zielzahlen unabhängig wählbar.

Für $r=2^j$ ist diese Parität das Bit $j$ von $s$. Schreibe $s=\sum_j s_j2^j$ in Binärdarstellung. Über $\mathbb F_2$ gilt $(1+u)^s=\prod_{j:s_j=1}(1+u^{2^j})$. Die Summe aller kleineren Potenzen $1+2+\dots+2^{j-1}$ ist $2^j-1$. Daher erhält man den Koeffizienten von $u^{2^j}$ genau dann, wenn $s_j=1$ ist. So berechnen die $b$ Abfragen mit $r=2^j$ für $0\le j<b$ den exakten Rest $s\bmod 2^b$.

### Gleichmäßige Laufzeitschranke

Jede Zeugenbeschreibung verwendet geometrisch abnehmende Bitbreiten. Die Kopien und die zusätzlichen Vergleiche auf der obersten Ebene führen zu $O(r)$ Objekten je Ebene. Der Streuungsparameter $c$ in Tulsyans Proposition 4.1 ist damit $O(r)$. Für die Zählung in einer Restklasse $a\bmod q$ genügt pro Kopie zusätzlich $m_i=qv_i+a$. Der Quotient ist eindeutig, und für Moduln und Restklassen mit $O(n)$ Bits bleibt die Bitbreite der obersten Ebene $O(n)$. [Tulsyan, Proposition 4.1](https://hexagonmath.org/pdf/2611.00116v1#page=5)

Wähle wie in der Quelle die größte Stufe mit $K^{40}\le n$. Da die Logarithmen aufeinanderfolgender Stufen ein beschränktes Verhältnis haben, ist $\ln K$ von der Größenordnung $\ln n$. Mit $g=3K^8$ und $d(n)=O(n^{3/4})$ ist $g\,d(n)=O(n^{19/20})$. Proposition 4.1 ergibt somit sowohl $U=O(rn)$ für die gemeinsam genutzten Bits als auch $gP=O(rn)$ für die summierte Knotenkapazität. Die lokalen Tabellen- und Interaktionsauswerter sind polynomial in der geometrisch gestuften Beschreibung und der Bitbreite. Diese Beschreibung enthält $O(r\log(n+2))$ Objekte und ist für $r$ polylogarithmisch in $n$ polynomial in $n$ kodiert.

In Tulsyans importiertem Satz 2.1 hat der Hauptterm des Laufzeitexponenten die Form $e_\ell K^2\lceil(U+gP/K)/K^2\rceil$ mit $e_\ell=O(1/\sqrt{\ln K})$. Er ist $O(rn/\sqrt{\ln(n+2)})$. Die zusätzlichen Exponenten aus $2gP/K$ und der Potenz $C_0K^{22}$ sind $O(rn/K)$ und $O(K^{22}\ln n)$. Beide sind kleiner, da $K=n^{\Theta(1)}$ und $K^{22}\le n^{11/20}$. Polynomielle Vorbereitung und die Zahl der Bitabfragen können in die Schranke aufgenommen werden. [Tulsyan, importierter Satz 2.1](https://hexagonmath.org/pdf/2611.00116v1#page=3) · [Stufenfolge des Zählverfahrens](https://hexagonmath.org/pdf/2611.00149#page=4)

Damit erhält man für jedes feste $0<\alpha<1/2$ und

$$
b=\left\lfloor\alpha \log_2\ln(n+2)\right\rfloor
$$

bei hinreichend großem $n$ die unteren $b$ Bits in deterministischer Zeit $2^{O(n/(\ln(n+2))^{1/2-\alpha})}$. Das ist eine einheitliche Schranke mit wachsender Bitanzahl. Sie setzt das importierte Zähltheorem und den Netzaufbau voraus. Die numerische Kontrolle enthält keine Ausführung oder neue Formalisierung dieses Backends.

## Vollständige Rekonstruktion mit einer Obergrenze

Sei $H=B-A+1$ und gelte $s\le T$. Sei $D=2^b\ge2$ der verfügbare Zählmodul. Für $T<D$ ist der Rest bereits die exakte Zählung. Ist $T\ge D$ und $H\ge2$, wähle verschiedene Primmoduln $q$ so, dass

$$
\left(\prod_q q\right)^{D-1}>(H-1)^{T-1}.
\tag{1}
$$

Für einen festen Zielprimwert $p\in I$ nenne einen Modul $q$ ungünstig, falls mindestens $D-1$ andere Primzahlen desselben Intervalls mit $p$ modulo $q$ übereinstimmen. Dann teilt $q^{D-1}$ das Produkt $\prod_{p'\ne p}|p'-p|$. Verschiedene ungünstige Primmoduln liefern teilerfremde Faktoren. Wären alle gewählten Moduln ungünstig, wäre dieses Produkt durch die linke Seite von (1) teilbar, obwohl es höchstens $(H-1)^{T-1}$ ist. Folglich liegt jedes $p$ für mindestens einen gewählten Modul in einer Restklasse mit insgesamt weniger als $D$ Primzahlen.

Die Primmoduln lassen sich der Größe nach erzeugen, bis die Produktbedingung erreicht ist. Nach dem Primzahlsatz ist der größte benötigte Modul

$$
Q=O\!\left(1+\frac{T-1}{D-1}\ln(H+1)\right).
$$

Der Produktvergleich kann mit ganzzahligen Potenzen erfolgen, indem man den Exponenten $(T-1)/(D-1)$ aufrundet. Für $T\ge D$ erhöht dies die Schranke nur um einen konstanten Faktor. Für Einpunktintervalle genügt eine direkte Zählabfrage. Der Trennungsschritt ähnelt dem Einsatz von Primmoduln bei sparsamer Polynominterpolation. Hier genügt es, jede Primzahl in mindestens einer Restklasse kleiner Besetzung zu finden. [Giorgi, Grenet und Perret du Cray](https://arxiv.org/abs/2202.08106)

### Primzahlen aus einem Zählrest gewinnen

Für jeden gewählten Modul $q$ und jede seiner Restklassen sei $k$ der zurückgegebene Zählrest modulo $D$. Aus diesem Intervall lassen sich $k$ echte Primzahlen gewinnen. Bei der Teilung in zwei Teilintervalle seien $\ell$ und $r$ deren Zählreste. Dann $\ell+r\equiv k\pmod D$ und wegen der nichtnegativen Restvertreter $\ell+r\ge k$. Man kann deshalb die Zielanzahl $k$ auf die beiden Teilintervalle verteilen und dabei höchstens $\ell$ beziehungsweise $r$ Primzahlen anfordern. Dieselbe Regel funktioniert für jede angeforderte Anzahl unterhalb des bekannten Zählrests. Bei einem Einzelpunkt mit positiver Anforderung ist dieser Punkt prim und liegt in der Restklasse.

Ist eine Restklasse mit weniger als $D$ Primzahlen besetzt, findet die Rekursion sie alle. In anderen Restklassen liefert sie möglicherweise eine Teilmenge. Die Vereinigung aller Ausgaben ist unter der Obergrenze $T$ trotzdem exakt, weil jeder Primwert in mindestens einer schwach besetzten Klasse liegt. Dabei kann man sowohl die Anzahl als auch die kleinste Primzahl aus der Vereinigung ablesen. Für $T<D$ genügt dieselbe Rekursion auf dem ganzen Intervall, ohne Restklassenteilung.

Die initialen Zählreste erfordern $O(Q^2)$ Abfragen, da die Summe der getesteten Moduln höchstens $O(Q^2)$ ist. Bei einem festen $q$ ist die Summe aller Zählreste höchstens $s$. Die Rekursion braucht höchstens $O(T\ln(H+1))$ weitere Abfragen je $q$, weil pro ausgegebener Primzahl nur ein Pfad der Binärtiefe besucht wird. Insgesamt sind es $O(Q^2+QT\ln(H+1))$ Zählaufrufe. Schon mit $D=2$ ist das bei $T=2^{o(n)}$ zusammen mit dem importierten Zähler subexponentiell. Das Ergebnis liefert für solche garantierten Eingaben eine deterministische, exakte Primzahlliste. Die Garantie $s\le T$ gehört zur Eingabe oder muss unabhängig bewiesen sein.

## Grenze für reine Paritätsabfragen

Das zweite Zählbit ist für ein beliebiges unbekanntes Teilmengenproblem selbst mit Zufall wesentlich schwieriger als Leerheit. Das gilt auch, wenn eine Abfrage die Parität über eine beliebige Teilmenge der Positionen liefern darf. Bei einer geraden Zahl $N$ von unabhängig gleichverteilten Eingabebits $x_i$ ist das zweite Bit der Anzahl

$$
f(x)=\sum_{i<j}x_i x_j\pmod2.
$$

Für eine fest gewählte Zufallsfolge führt jedes Transkript eines adaptiven Algorithmus auf einen affinen Raum $a+V$ der Kodimension $d\le q$, wobei $q$ das maximale Abfragebudget ist. Bedingt auf das Transkript ist die uniforme Eingabe gleichverteilt auf diesem Raum.

Die Polarform $B_f(u,v)=f(u+v)+f(u)+f(v)$ ist für gerades $N$ nicht entartet. Denn $B_f(u,v)=(\sum_i u_i)(\sum_i v_i)+\sum_i u_iv_i$. Ein Vektor im Kern müsste konstant gleich $\sum_i u_i$ sein, was bei geradem $N$ nur für den Nullvektor gilt. Also hat $V^\perp$ Dimension $d$ und das Radikal $V\cap V^\perp$ Dimension höchstens $d$. Quadriert man den mittleren Wert von $(-1)^{f(x)}$ auf $a+V$, bleibt nach Summation über die Verschiebung $t\in V$ nur das Radikal übrig. Für $t\notin V^\perp$ hebt sich der mittlere Faktor $(-1)^{B_f(v,t)}$ auf. Damit

$$
\left|\mathbb E_{x\in a+V}(-1)^{f(x)}\right|^2
\le\frac{|V\cap V^\perp|}{|V|}
\le 2^{2d-N}.
$$

Jede Vorhersage des zweiten Bits hat folglich mittlere Erfolgswahrscheinlichkeit höchstens $(1+2^{q-N/2})/2$. Die Schranke bleibt beim Mitteln über die Zufallsfolge erhalten. Für Erfolgswahrscheinlichkeit mindestens $2/3$ auf jeder Eingabe sind also mindestens $N/2-O(1)$ Paritätsabfragen nötig. Für ungerades $N$ fixiert man das letzte Bit.

Das ist eine Schranke für einen reinen Paritätszugriff auf beliebige Mengen, unabhängig von der Form der Filter. Die gemeinsamen arithmetischen Zeugen im ersten Abschnitt zählen dagegen Tupel von Zielzahlen und nutzen die arithmetische Definition der Primzahlen. Die Schranke begrenzt die bloße Nachverarbeitung einzelner Paritätsantworten und liefert keine Laufzeituntergrenze für arithmetische Primzahlzählung.

## Kontrolle und offene Reichweite

[pim_phase12.py](pim_phase12.py) kontrolliert die Zeugenidentitäten durch ganzzahlige Koeffizientenrechnung. Alle 4.656 Intervallzahlen bis 96 stimmten modulo 32 mit einem separaten Sieb überein. Für jedes der Module 2, 4 und 8 wurden 2.186 Intervalle mit bestätigter Obergrenze 6 vollständig rekonstruiert. Ein bewusst zu kleiner Wert für $T$ zeigt, dass dann trotz korrekter Teilausgaben Primzahlen fehlen können. Die Korrelationsschranke wurde für 4.096 Paare linearer Abfragen auf sechs Bits überprüft.

Reproduzierbar mit `python -B Forschungsdateien/pim_phase12.py`. Das Skript verwendet eine Referenzauswertung für kleine Eingaben. Die einheitliche exakte Zählung in beliebig dichten Intervallen und damit eine allgemeine deterministische Nachfolgersuche mit der subexponentiellen Laufzeitschranke bleiben offen. Eine unabhängige Prüfung der Neuartigkeit steht aus.

# Restklassen und die Vorhersage der nächsten Primzahl

Der Ausgangspunkt ist die Frage nach der Informationskompression in [Phase 6](../Chatverlauf.md#6-eine-neue-forschungsrichtung-informationskompression). Betrachtet werden echte Primzahllücken. Die Wahrscheinlichkeit entsteht durch gleichmäßige Auswahl einer Ausgangsprimzahl in einem Intervall.

## Aussage

Sei $X$ groß, $0<\delta<1$ fest und $1\le M\le X^\delta$. Sei $P$ gleichverteilt auf den Primzahlen in $(X,2X]$. Schreibe $G=P^+-P$ für die Lücke zur nächsten Primzahl und $R=P\bmod M$. Setze $D=\varphi(M)/M$ und $\Lambda=D\ln X$. Die Entropie wird in Bits gemessen. Gleichmäßig in $M$ gilt

$$
H(G\mid R)=\log_2\Lambda+O_\delta(1).
$$

Ein Verfahren darf für jede Restklasse bis zu $K$ Lücken nennen, wobei $K\ge1$ eine ganze Zahl ist. Für jedes feste $0<\epsilon<1$ ist seine Trefferwahrscheinlichkeit höchstens

$$
O_{\delta,\epsilon}\!\left(\min\{1,(K/\Lambda)^{1-\epsilon}\}\right).
$$

Die ersten $\lceil C_\eta\Lambda\rceil$ positiven Offsets $g$ mit $\gcd(R+g,M)=1$ enthalten $G$ mit Wahrscheinlichkeit mindestens $1-\eta$ für jedes feste $0<\eta<1$ und hinreichend großes $C_\eta$. Damit ist die optimale Größenordnung einer Kandidatenliste für jede feste Trefferquote in $(0,1)$ gleich $\Lambda$.

Auch wenn das Verfahren zusätzlich ein beliebiges Signal mit höchstens $2^b$ möglichen Werten je Restklasse erhält, muss $b\ge\log_2\Lambda-O_\delta(1)$ gelten, um eine feste positive Trefferquote mit einer einzelnen Ausgabe zu erreichen. Die Konstante hängt von der gewünschten Trefferquote ab. Ein Signal, das den Rang in der Liste der ersten $O_\eta(\Lambda)$ zulässigen Offsets oder einen Überlauf codiert, erreicht diese Größenordnung. Die Aussage betrifft den Informationsgehalt des Signals. Sie setzt keine effiziente Berechnung des Signals voraus.

Für das Primorial $M=\prod_{\ell\le q}\ell$ ergibt der Satz von Mertens für $q\ge2$

$$
H(G\mid P\bmod M)=\log_2\ln X-\log_2\ln q+O_\delta(1).
$$

Da $H(G)=\log_2\ln X+O(1)$ der Fall $M=1$ ist, beträgt der Informationsgewinn in diesem Bereich $\log_2\ln q+O_\delta(1)$ Bits. Die Schranken gelten ohne Annahmen über die Unabhängigkeit von Primzahlen und ohne die Riemannsche Vermutung.

## Gleichmäßige Abschätzung für Primzahlpaare

Definiere

$$
W(h)=\prod_{\substack{\ell\mid h\\\ell>2\\\ell\ {\rm prim}}}
\frac{\ell-1}{\ell-2}.
$$

Für jede Restklasse $a\bmod M$ und ganze Zahl $h>0$ ist die Anzahl der Primzahlen $X<p\le2X$ mit $p\equiv a\bmod M$ und $p+h$ prim höchstens

$$
C_\delta\frac{X}{M D^2(\ln X)^2}W(h).
\tag{1}
$$

Falls $\gcd(a(a+h),M)>1$, ist diese Anzahl null, weil $M<X$. Ist $h$ ungerade, ist sie für $X>2$ ebenfalls null. Verwende sonst $p=a+Mk$ und siebe $k$ in einem Intervall der Länge $Y=X/M$. Für einen Primteiler $\ell$ der Siebmenge mit $\ell\nmid M$ gibt es $\nu(\ell)=1$ ausgeschlossene Restklasse, falls $\ell\mid h$, und sonst zwei. Das chinesische Resttheorem gibt für quadratfreie $d$ aus diesen Primzahlen einen Hauptterm $Y\nu(d)/d$ und einen Rest von Betrag höchstens $\nu(d)=\prod_{\ell\mid d}\nu(\ell)$.

Im oberen Selberg-Sieb setze $B=Y^{1/10}$ und verwende die Primzahlen $\ell\le z=B^c$ mit $\ell\nmid M$, wobei $c>0$ eine hinreichend kleine absolute Konstante ist. Jedes gesuchte Primzahlpaar überlebt, weil beide Primzahlen größer als $z$ sind. Mit $u(\ell)=\nu(\ell)/(\ell-\nu(\ell))$, multiplikativ auf quadratfreien Siebteilern fortgesetzt, liefert das Sieb

$$
\frac{Y}{\sum_{d\le B}u(d)}
+O\!\left(\sum_{d\le B^2}6^{\omega(d)}\right)
$$

als obere Schranke. Hier und im Nenner laufen die Summen über Teiler des Siebprimprodukts. Die Fehlerschranke folgt aus dem Gewicht $\tau_3(d)$ des Selberg-Siebs und $\nu(d)\le2^{\omega(d)}$. Sie ist $O(B^2(1+\ln B)^5)$, da $6^{\omega(d)}\le\tau_6(d)$ und $\sum_{d\le U}\tau_6(d)\le U(1+\ln U)^5$. [Selberg-Sieb, Satz 30](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/#:~:text=Theorem%2030%20(Selberg%20sieve%20upper%20bound))

Mindestens die Hälfte der Gesamtmasse $\prod_{\ell\le z,\ell\nmid M}(1+u(\ell))$ liegt bei $d\le B$. Dazu normiere die Gewichte $u(d)$ zur Wahrscheinlichkeit. Jede Primzahl $\ell$ wird unabhängig mit Wahrscheinlichkeit $\nu(\ell)/\ell$ in $d$ aufgenommen. Dann ist $\mathbb E\ln d\le 2\sum_{\ell\le z}\ln\ell/\ell\ll\ln z\le \tfrac12\ln B$ bei festem kleinen $c$. Markovs Ungleichung liefert die Aussage.

Für $\ell>2$ gilt $1-2/\ell\le(1-1/\ell)^2$. Die Fälle $\ell\mid h$ multiplizieren dieses Siebprodukt relativ zum Faktor $1-2/\ell$ mit den Faktoren in $W(h)$. Der Faktor bei 2 kostet höchstens den konstanten Faktor 2 relativ zu $(1-1/2)^2$. Mertens liefert somit

$$
\prod_{\substack{\ell\le z\\\ell\nmid M}}
(1-\nu(\ell)/\ell)
\ll \frac{W(h)}{D^2(\ln z)^2}.
$$

Weil $\ln z\asymp_\delta\ln X$ und $B^2(1+\ln B)^5\ll Y/(\ln Y)^2$, folgt (1). Die Konstanten sind unabhängig von $a,M,h$. Das Argument verwendet nur obere Schranken für Primzahlpaare. [Vergleichbarer Einsatz der Paarabschätzung für aufeinanderfolgende Primzahlen](https://arxiv.org/html/2508.06463v1#S2.E14)

## Kontrolle des Faktors $W(G)$

Die Anzahl der Ausgangsprimzahlen ist nach dem Primzahlsatz $N\sim X/\ln X$. Die Summe ihrer Lücken teleskopiert über aufeinanderfolgende Primzahlen. Das Bertrandsche Postulat liefert eine Primzahl zwischen $2X$ und $4X$. Damit ist $\mathbb E G\ll\ln X$. Aus (1) mit $M=1$ folgt $\Pr(G=h)\ll W(h)/\ln X$.

Für jedes feste $s>0$ erhält man durch Ausmultiplizieren über quadratfreie Teiler

$$
\sum_{1\le h\le U}W(h)^s
\le U\prod_{\ell>2}
\left(1+\frac{((\ell-1)/(\ell-2))^s-1}{\ell}\right)\ll_s U.
$$

Das Euler-Produkt konvergiert, weil seine Faktoren für festes $s$ von der Form $1+O_s(\ell^{-2})$ sind. Für $t\ge1$ und jedes feste $m>0$ gilt

$$
\Pr(W(G)>t)
\ll \frac{\ln X}{U}+\frac{1}{\ln X}
         \sum_{\substack{h\le U\\ W(h)>t}}W(h)
\ll_m \frac{\ln X}{U}+\frac{U}{t^m\ln X}.
$$

Die Wahl $U=\ln X\,t^{m/2}$ ergibt $\Pr(W(G)>t)\ll_m t^{-m/2}$. Insbesondere bleibt $\mathbb E\log_2 W(G)$ durch Integration dieser Abschätzung beschränkt.

## Entropie und Kandidatenlisten

Teile (1) durch $N$. Das Ereignis $R=a,G=h$ verlangt ein Primzahlpaar und erfüllt daher

$$
\Pr(R=a,G=h)\le\frac{C_\delta W(h)}{\varphi(M)\Lambda}.
\tag{2}
$$

Bilde den Erwartungswert des negativen Zweierlogarithmus. Aus (2) und der Kontrolle von $\mathbb E\log_2 W(G)$ folgt $H(R,G)\ge\log_2(\varphi(M)\Lambda)-O_\delta(1)$. Da $H(R)\le\log_2\varphi(M)$, ergibt sich die untere Entropieschranke.

Für die obere Schranke sei $J$ der Rang von $G$ in der sortierten Liste der positiven Offsets $g$, für die $\gcd(R+g,M)=1$. Bei gegebenem $R$ entsprechen sich $G$ und $J$ eindeutig. Die Summe aller Ränge ist die Anzahl der zu $M$ teilerfremden Zahlen zwischen der ersten Ausgangsprimzahl exklusiv und der letzten Folgeprimzahl inklusiv. Das folgt daraus, dass die Intervalle $(P,P^+]$ disjunkt sind und aneinander anschließen. Jedes vollständige Intervall von $M$ ganzen Zahlen enthält genau $\varphi(M)$ solche Zahlen. Das gesamte betrachtete Intervall liegt in $[1,4X]$. Damit ist $\mathbb E J\ll D X/N\ll\Lambda$. Aus dem Primzahlsatz folgt außerdem, dass die erste Ausgangsprimzahl bei $X+o(X)$ und die letzte Folgeprimzahl bei $2X+o(X)$ liegt. Die Anzahl der zu $M$ teilerfremden Zahlen im Intervall der Länge $L=X+o(X)$ ist $DL+O(\varphi(M))$. Folglich gilt gleichmäßig für $M\le X^\delta$ sogar $\mathbb E J=(1+o(1))\Lambda$.

Für eine positive ganzzahlige Variable mit Mittelwert $\mu$ liefert der Vergleich mit der geometrischen Verteilung desselben Mittelwerts die Schranke $H(J)\le \log_2\mu+\log_2 e$. Der Fall $\mu=1$ ist deterministisch. Für $\mu>1$ folgt dies aus der Nichtnegativität der relativen Entropie und der Kreuzentropie $\log_2\mu+(\mu-1)\log_2(\mu/(\mu-1))$. Es folgt $H(G\mid R)=H(J\mid R)\le H(J)\le\log_2\Lambda+O(1)$. Markov liefert zugleich $\Pr(J>K)\ll\Lambda/K$ und beweist die erreichbare Listengröße.

Für die obere Schranke einer beliebigen Liste summiere (2) über höchstens $K$ Einträge je Restklasse mit $W(h)\le t$. Die übrigen Treffer sind in $\{W(G)>t\}$ enthalten. Damit

$$
\Pr(G\ {\rm in\ der\ Liste})\ll_{\delta,m}Kt/\Lambda+t^{-m/2}.
$$

Für $K\le\Lambda$ setze $t=(\Lambda/K)^\epsilon$ und $m=2(1-\epsilon)/\epsilon$. Dadurch folgt die behauptete Schranke. Die Signalvariante ergibt sich, indem man für jede Restklasse die möglichen Ausgaben über alle Signalwerte sammelt.

## Adaptive Abfrage von Restklassen

Ein Verfahren darf den nächsten Modul anhand bisheriger Antworten auswählen. Für festes $X$ entspricht jedes erreichbare Endblatt $v$ genau einer Restklasse modulo dem kleinsten gemeinsamen Vielfachen $M_v$ der auf seinem Pfad abgefragten Moduln. Das folgt aus dem verallgemeinerten chinesischen Restsatz. Angenommen, jedes erreichbare $M_v$ erfüllt $M_v\le X^\delta$. Schreibe $V$ für das erreichte Blatt, $D_v=\varphi(M_v)/M_v$ und $\Lambda_v=D_v\ln X$.

Für die Blätter mit reduzierter Restklasse bilden die Gewichte $Q(v)=1/\varphi(M_v)$ eine Subwahrscheinlichkeit. Wähle zum Beweis eine gleichverteilte reduzierte Restklasse modulo dem kleinsten gemeinsamen Vielfachen aller Blattmoduln. Ihre Reduktion modulo $M_v$ ist gleichverteilt, weil die Abbildung zwischen den Einheitengruppen surjektiv ist. Die Blattklassen sind disjunkt, weshalb $\sum_v Q(v)\le1$. Der Baum kann für festes $X$ auf seine endlich vielen erreichbaren Blätter beschränkt werden, da nur endlich viele Paare aus $M_v\le X^\delta$ und Restklasse möglich sind.

Wende (2) im Blatt an. Es gilt $\Pr(V=v,G=h)\le C_\delta Q(v)W(h)/\Lambda_v$. Wie oben folgt

$$
H(G\mid V)\ge
\mathbb E\log_2\Lambda_V-O_\delta(1),
$$

weil $\sum_v\Pr(V=v)\log_2(\Pr(V=v)/Q(v))\ge0$. Für Blätter mit jeweils höchstens $K$ Ausgaben ist die Trefferwahrscheinlichkeit $\ll_{\delta,m} Kt/\min_v\Lambda_v+t^{-m/2}$.

Mertens ergibt $D_v\gg 1/\ln\ln X$. Die Primteiler bis $\ln X$ können das Produkt für $D_v$ höchstens bis zum entsprechenden Mertens-Produkt senken. Für Primteiler größer als $\ln X$ ist ihre Anzahl höchstens $\ln M_v/\ln\ln X$. Die Summe ihrer Reziproken ist somit $O(1/\ln\ln X)$, und ihr Produkt $\prod_{\ell\mid M_v,\ell>\ln X}(1-1/\ell)$ bleibt von null getrennt. Insbesondere gehen bei jeder solchen adaptiven Einzelvorhersage die Trefferquoten gegen null. Für eine feste positive Trefferquote braucht die Liste $\Omega_\delta(\ln X/\ln\ln X)$ Einträge, wobei die Konstante von der Trefferquote abhängt. Diese Größenordnung wird bereits durch einen festen Modul je $X$ erreicht. Wähle ein Primorial mit $q=(\delta/2)\ln X$. Der Primzahlsatz ergibt $\ln M=(1+o(1))q$, also $M\le X^\delta$, und Mertens liefert $\Lambda\asymp_\delta\ln X/\ln\ln X$. Die ersten $O_\eta(\Lambda)$ zulässigen Kandidaten erreichen die geforderte Quote.

## Einordnung

Goertzel und Lauritzen untersuchen unter anderem Listen ohne Restklasseninformation und leiten aus einer Kollisionsschranke eine untere Entropieschranke $\log_2\ln X-O(\log_2\ln\ln X)$ ab. Hier entsteht durch das Mittel über den Paarfaktor $W(G)$ ein Fehler von $O(1)$ bei $M=1$. Die bedingte Fassung gibt zusätzlich eine gleichmäßige Aussage für wachsende und adaptiv gewählte Moduln. Die wissenschaftliche Neuheit dieser Fassung bleibt zu prüfen. [Goertzel und Lauritzen, Abschnitte 6 und 7](https://arxiv.org/html/2605.12504v1#S6)

Das Ergebnis beschränkt die Information aus Restklassen. Die Laufzeitfrage für einen Algorithmus, der die vollständige Ausgangsprimzahl erhält und beliebige Operationen verwenden darf, bleibt offen.

## Numerische Kontrolle

[pim_phase7.py](pim_phase7.py) misst die empirische Entropie und prüft die Identität für die Summe der Ränge. Für die Trefferquote des empirischen Restklassen-Prädiktors bestimmt der erste Teil eines Intervalls den häufigsten beobachteten Abstand je Restklasse. Gemessen wird auf seinen späteren Primzahlen. Eine im Training unbeobachtete Restklasse verwendet den ersten zulässigen Siebkandidaten. Die rückblickende Optimierung derselben Testdaten dient zur Quantifizierung des Effekts dünn besetzter Restklassen.

Im Testintervall $(30\,000\,000,40\,000\,000]$ ergeben sich aus 575.795 Ausgangsprimzahlen folgende Werte. Die Entropie beruht auf den beobachteten Häufigkeiten in diesem Testintervall.

| Siebgrenze $q$ | Testlücken je beobachteter Restklasse | Empirisches $H(G\mid R)$ in Bits | Erster Kandidat | Trainierter Prädiktor | Rückblickendes Optimum |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 11.995,7 | 3,2288 | 24,2824 % | 24,2824 % | 24,2824 % |
| 11 | 1.199,6 | 3,0573 | 26,9804 % | 26,9804 % | 26,9804 % |
| 13 | 100,0 | 2,8207 | 29,4438 % | 28,6333 % | 29,7847 % |
| 17 | 6,2 | 1,8661 | 31,4049 % | 25,9321 % | 41,7077 % |

Bei $q=17$ hat die rückblickende Auswahl pro Restklasse zu wenige Beobachtungen, um als Schätzung der künftigen Trefferquote zu dienen. Im kleinsten Testintervall kommt jede beobachtete Restklasse nur einmal vor. Das erzeugt rückblickend 100 Prozent und eine empirische bedingte Entropie von null, obwohl der trainierte Prädiktor im Test 32,66 Prozent erreicht.

Aus dem Projektverzeichnis reproduzierbar mit `python -B Forschungsdateien/pim_phase7.py`. Das Skript verwendet NumPy und das Sieb aus Phase 6.

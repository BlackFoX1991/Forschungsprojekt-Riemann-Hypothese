# Adaptive Primzahlabfragen bei unvollständiger Eingabe

Die [Restklassenschranke aus Phase 7](pim_phase7_beweis.md) beschränkt die Erfolgsaussicht einer Kandidatenliste. Hier kommen adaptive Primzahltests hinzu. Auch wenn ein Verfahren vorwärts und rückwärts testen und Testpositionen zu Blöcken zusammenfassen darf, braucht es für eine feste positive Trefferquote im Mittel $\Omega(\ln X/\ln\ln X)$ untersuchte Positionen. Das Prüfen der ersten zulässigen Positionen nach einem Primorialsieb erreicht diese Größenordnung.

## Modell und Satz

Sei $P$ gleichverteilt unter den Primzahlen in $(X,2X]$ und $G=P^+-P$. Das Verfahren kennt $X$. Informationen über $P$ erhält es durch

- Vergleiche $P\le t$ mit selbst gewählten Schwellen,
- Abfragen $P\bmod m$ mit selbst gewählten Moduln,
- Primzahlabfragen zu $P+h$ für selbst gewählte ganze Offsets $h\ne0$.

Jede Wahl darf von allen vorigen Antworten und von Zufallsbits abhängen. Ein Block darf eine beliebige Funktion der Primzahlbits seiner Positionen liefern, etwa Existenz, Zahl oder Parität. Für das Budget zählen die verschiedenen geprüften Offsets, auch wenn eine einzige Blockantwort mehrere Positionen zusammenfasst. Ein nichtpositives $P+h$ liefert das Bit null. Der Offset null ist bereits als prim bekannt und kann aus jedem Block entfernt werden, indem die Antwortfunktion dieses Bit fest auf eins setzt.

Die Vergleiche bestimmen entlang eines Pfads ein Intervall $I$ und die abgefragten Restklassen bestimmen, falls vereinbar, eine gemeinsame Restklasse $a\bmod M$. Dabei ist $M$ das kleinste gemeinsame Vielfache der bisher abgefragten Moduln. Fixiere $0<\kappa<1$ und $B\ge2$. Bei jeder Primzahlabfrage und bei der Ausgabe soll $|I|/M\ge X^\kappa$ gelten. Getestete Offsets erfüllen $\ln(2+|h|)\le(\ln X)^B$. Insbesondere dürfen ihre Bitlängen polynomial in der Bitlänge von $P$ wachsen.

Für jede ganze Zahl $K\ge0$ und jede maximale Ausgabelistengröße $J\ge1$ gilt

$$
\Pr\bigl(G\text{ steht in der Liste und es wurden höchstens }K
\text{ Positionen geprüft}\bigr)
\ll_{\kappa,B}(K+J)\frac{\ln\ln X}{\ln X}.
\tag{1}
$$

Die Aussage gilt gleichmäßig über die Strategien und verwendet tatsächliche Primzahlen. Ein Verfahren kann beim Überschreiten der Modellgrenzen abbrechen. Dann erfasst die Schranke die erfolgreichen Läufe, die innerhalb der Grenzen bleiben. Die Ausgabe ist der Lückenwert $G$ oder eine Liste solcher Werte.

## Primzahlpaare nach zusätzlicher Zerlegung

Setze $y=(\kappa/4)\ln X$ und $Q=\prod_{\ell\le y}\ell$, wobei das Produkt über Primzahlen läuft. Für den Beweis verfeinern wir einen Zustand $(I,a\bmod M)$ nach $P\bmod Q$. Diese Zerlegung ändert die Entscheidungen des Verfahrens nicht. Jede verfeinerte Klasse hat Modul $M'=\operatorname{kgV}(M,Q)$. Der Primzahlsatz gibt $Q\le X^{\kappa/2}$ für hinreichend großes $X$. Also ist die Länge der zu siebenden Progression $Y=|I|/M'\ge X^{\kappa/2}$.

Schreibe $D'=\varphi(M')/M'$. Die Beweisführung für Primzahlpaare aus Phase 7 ergibt für festes $h\ne0$

$$
\#\{p\in I : p\equiv a'\pmod{M'},\ p,\ p+h\text{ prim}\}
\ll_\kappa
\frac{|I|}{M'(D')^2(\ln X)^2}
\prod_{\substack{\ell>2,\ \ell\mid h\\ \ell\nmid M' }}
\frac{\ell-1}{\ell-2}.
\tag{2}
$$

Hier wird im Selberg-Sieb über die Variable $k$ mit $p=a'+M'k$ gesiebt. Die ausgesiebten Klassen modulo $\ell\nmid M'$ sind durch $p$ und $p+h$ gegeben. Es gibt eine Klasse für $\ell\mid h$ und zwei für $\ell\nmid h$. Daher tragen in der Paarabschätzung nur Primteiler von $h$ außerhalb von $M'$ zum zusätzlichen Produkt bei. Die logarithmische Größenordnung des Siebs bleibt wegen $Y\ge X^{\kappa/2}$ gleich $\ln X$.

Für negative Offsets kommen zwei Randfälle hinzu. Ein positives $p+h$ unterhalb der Siebgrenze $z=Y^c$ mit festem kleinem $c>0$ kann eine ausgesiebte Primzahl sein. Das betrifft höchstens $z$ Werte von $p$. Wenn $\gcd(a'+h,M')>1$, kommen nur $p+h$ infrage, die gleich einem Primteiler von $M'$ sind. Das betrifft höchstens $O(\ln X)$ Werte. Beide Fehler passen in $O_\kappa(Y/(\ln X)^2)$. Für die Ausgangsprimzahl $p>X\ge M'$ kommen ausschließlich reduzierte Klassen $a'$ vor. [Selberg-Sieb, Satz 30](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/#:~:text=Theorem%2030%20(Selberg%20sieve%20upper%20bound))

Das Produkt in (2) bleibt für alle zugelassenen Offsets beschränkt. Es enthält nur Primzahlen größer als $y$. Setze $Z=(\ln X)^B$. Bis $Z$ ist selbst das Produkt über sämtliche Primzahlen zwischen $y$ und $Z$ nach Mertens $O_B(\ln Z/\ln y)=O_{\kappa,B}(1)$. Dafür verwendet man $(\ell-1)/(\ell-2)=(1-1/\ell)^{-1}(1+O(\ell^{-2}))$. Oberhalb von $Z$ beträgt die Summe der Reziproken der Primteiler von $|h|$ höchstens $\ln(2+|h|)/(Z\ln Z)$. Das folgt aus der höchstens $\ln(2+|h|)/\ln Z$ großen Anzahl dieser Faktoren. Auch ihr Produkt ist folglich beschränkt.

Ferner gilt $D'\gg1/\ln\ln X$. Die Primteiler bis $\ln X$ verringern das Produkt für $D'$ höchstens auf das Mertens-Produkt bis $\ln X$. Der Beitrag der größeren Primteiler bleibt von null getrennt, weil $M'\le X$ und die Summe ihrer Reziproken höchstens $1/\ln\ln X$ beträgt.

Teilen wir (2) durch die Zahl $(1+o(1))X/\ln X$ der möglichen Ausgangsprimzahlen, folgt für jede einzelne verfeinerte Zelle und jeden zugelassenen Offset

$$
\Pr\bigl(P\in I,\ P\bmod M'=a',\ P+h\text{ prim}\bigr)
\ll_{\kappa,B}
\frac{\ln\ln X}{\ln X}\,
\frac{|I|}{X\varphi(M')}.
\tag{3}
$$

## Entscheidungspfade bis zur ersten positiven Antwort

Fixiere zunächst die Zufallsbits und begrenze das Verfahren auf $K$ verschiedene Positionen. Für den Beweis darf das Verfahren jeden Block intern in einzelne Primzahlbits zerlegen und erst nach dem letzten Bit seine Blockfunktion auswerten. Schon geprüfte Positionen können intern gespeichert werden. Das verändert die vom Verfahren gesehenen Antworten und die Zahl der verschiedenen Positionen nicht.

Betrachte die Entscheidungsstruktur, in der alle intern abgefragten Primzahlbits null sind. Für ein festes $j$ mit $1\le j\le K$ bilden die Knoten unmittelbar vor dem $j$-ten neuen Bit paarweise getrennte Zustände in einem Hilfsraum. Um das zu sehen, wähle unabhängig voneinander eine gleichverteilte reelle Position in $(X,2X]$ und eine gleichverteilte reduzierte Restklasse modulo einem gemeinsamen Vielfachen aller verwendeten Moduln samt $Q$. Die Vergleiche werden anhand der reellen Position und die Restklassenabfragen anhand dieser reduzierten Restklasse beantwortet. Jede Kombination besucht höchstens einen der betrachteten Knoten. Nach Verfeinerung mit $Q$ ist das Maß eines Zustands genau $|I|/(X\varphi(M'))$, da die Reduktion auf die Einheitengruppe modulo $M'$ gleichverteilt ist. Somit summieren sich diese Maße über die Zustände vor dem $j$-ten Bit zu höchstens eins. Dasselbe gilt für die Ausgabeknoten unter lauter Nullantworten.

Für diese Argumentation kann man das Verfahren zunächst nach endlich vielen Operationen abbrechen. Der gemeinsame Modul existiert dann für einen endlichen Baum. Anschließend lässt sich die Grenze anheben, weil jeder terminierende erfolgreiche Lauf schon nach endlich vielen Operationen erfasst wird. Ein Zustand, der die Informationsgrenze verletzt, endet durch Abbruch vor weiteren Primzahltests oder Ausgaben.

Falls beim tatsächlichen Lauf erstmals das $j$-te neue Primzahlbit eins ist, stimmt der Ablauf bis zu diesem Bit mit dem betrachteten Nullpfad überein. Der getestete Offset ist in jeder verfeinerten Zelle fest. Das Summieren von (3) über die disjunkten Zustände zeigt, dass die Wahrscheinlichkeit für ein erstes positives Bit an dieser Stelle $O_{\kappa,B}(\ln\ln X/\ln X)$ ist. Die Summe über $j$ liefert den Term mit $K$.

Erhält der tatsächliche Lauf ausschließlich Nullbits, ist die Liste in jedem Ausgabeknoten fest. Ein korrekter Abstand $h$ verlangt $P+h$ prim. Nach dem Bertrandschen Postulat genügt es, mögliche Ausgaben bis $2X$ zu berücksichtigen, sodass diese Offsets ebenfalls die Längenbedingung erfüllen. Anwendung von (3) auf höchstens $J$ Ausgaben je Knoten ergibt den verbleibenden Term. Für Zufallsverfahren mittelt man die gleichmäßige Schranke über die Zufallsbits. Für das Ereignis mit höchstens $K$ Positionen genügt der vor der nächsten neuen Position abgeschnittene Algorithmus. Das beweist (1).

## Mittlere Kosten und erreichbare Größenordnung

Setze $\Lambda_X=\ln X/\ln\ln X$. Bei einer festen Einzelausgabe und Erfolgswahrscheinlichkeit mindestens $\eta>0$ ist die erwartete Zahl verschiedener Prüfpositionen $\Omega_{\kappa,B,\eta}(\Lambda_X)$. Wähle dazu $K=\lfloor c\eta\Lambda_X\rfloor$ mit hinreichend kleinem $c>0$. Nach (1) ist höchstens die Hälfte der geforderten Erfolgswahrscheinlichkeit durch Läufe mit Kosten höchstens $K$ erklärbar. Die übrigen erfolgreichen Läufe kosten jeweils mehr als $K$.

Die Größenordnung ist erreichbar. Wähle einen festen Primorialmodul $M$ mit Siebgrenze $q=((1-\kappa)/2)\ln X$. Der Primzahlsatz liefert $X/M\ge X^\kappa$ für große $X$. Frage $P\bmod M$ ab und teste die nach Größe geordneten positiven Offsets mit $\gcd(P+h,M)=1$, bis ein Test positiv ist. Der erste Treffer ist die nächste Primzahl. Alle ausgeschlossenen Zahlen liegen oberhalb der Primteiler von $M$.

Die Zahl $R(P)$ der Prüfungen ist der Rang des ersten Treffers unter den zulässigen Offsets. Über alle Ausgangsprimzahlen in $(X,2X]$ summiert er sich zur Zahl der zu $M$ teilerfremden ganzen Zahlen zwischen der ersten Ausgangsprimzahl exklusiv und der letzten Folgeprimzahl inklusiv. Die betreffenden Intervalle $(p,p^+]$ schließen lückenlos aneinander an. Das gesamte Intervall hat nach dem Primzahlsatz Länge $X+o(X)$ und enthält pro vollem Abschnitt der Länge $M$ genau $\varphi(M)$ zulässige Zahlen. Der verbleibende Abschnitt trägt höchstens $\varphi(M)$ bei. Damit

$$
\mathbb E R(P)
=(1+o(1))\frac{\varphi(M)}{M}\ln X
=(e^{-\gamma}+o(1))\frac{\ln X}{\ln\ln X},
$$

wobei $\gamma$ die Euler-Mascheroni-Konstante ist. Diese asymptotische Konstante gehört zum angegebenen sequentiellen Verfahren. Für adaptive Verfahren liefert (1) die passende Größenordnung.

Ein billiges Blockverfahren kann den Rechenaufwand für viele Positionen senken. Der Satz bewertet die Zahl der abgedeckten Positionen, unabhängig von deren Rechenkosten. Die allgemeine Laufzeitfrage für Algorithmen mit Zugriff auf die vollständige Eingabe $P$ bleibt offen. Goertzel und Lauritzen untersuchen diese umfassendere Frage in einem Turingmaschinenmodell und geben Siebschranken für kleine Ausgabelisten. Die wissenschaftliche Neuheit der hiesigen Abfrageschranke bleibt zu prüfen. [Goertzel und Lauritzen](https://arxiv.org/html/2605.12504v1#S2.SS3)

## Endliche Kontrollrechnung

[pim_phase10.py](pim_phase10.py) berechnet per dynamischer Programmierung die beste Trefferquote eines Entscheidungsbaums mit bis zu zwei Primzahltests, einer Einzelausgabe und bekannter Restklasse modulo 210. Die erlaubten Testoffsets sind die geraden Offsets von $-40$ bis $-2$ sowie von $2$ bis $80$. Für jede Restklasse dient die frühere Hälfte der beobachteten Ausgangsprimzahlen als Trainingsdaten, die spätere Hälfte als Testdaten. Die Kontrollrechnung prüft auch die im Beweis verwendete Inklusion in die Vereinigung der Primzahlpaarereignisse entlang des Nullpfads.

Für zwei Tests ergaben sich folgende Trefferquoten. Die sequentielle Strategie testet die ersten beiden zulässigen Positionen und gibt bei zwei negativen Antworten die dritte als Tipp aus. Das Optimum auf dem Testdatensatz verwendet dessen Ergebnisse zur Auswahl der Politik und ist ein rückblickender Vergleichswert.

| Ausgangsintervall | Testprimzahlen | Sequentielle Strategie | Auf Trainingsdaten optimiert | Rückblickendes Optimum |
| --- | ---: | ---: | ---: | ---: |
| $(100\,000,200\,000]$ | 4.209 | 73,6517 % | 72,7251 % | 73,7705 % |
| $(1\,000\,000,2\,000\,000]$ | 35.230 | 65,5606 % | 65,5606 % | 65,5606 % |

Im größeren Test erreicht die sequentielle Strategie das Optimum über alle betrachteten Entscheidungsbäume auch bei null und bei einem Test. Die Aussage bezieht sich auf diese endlichen Daten, die zugelassenen Testoffsets und die drei geprüften Budgets.

Reproduzierbar mit `python -B Forschungsdateien/pim_phase10.py`. Das Skript verwendet NumPy und das Prüfsieb aus Phase 6.

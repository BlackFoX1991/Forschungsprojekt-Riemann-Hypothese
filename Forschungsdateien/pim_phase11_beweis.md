# Randomisierte Suche nach der nächsten Primzahl mit gefilterter Parität

Sei $x\ge2$ vollständig in Binärdarstellung gegeben und $n=\mathrm{bitlen}(2x)$. Aus dem von Anthropic und Tulsyan beschriebenen Zählnetz folgt eine randomisierte Suche, die die kleinste Primzahl strikt oberhalb von $x$ mit Wahrscheinlichkeit mindestens $1-\varepsilon$ liefert. Der Worst-Case-Aufwand beträgt

$$
2^{O(n/\sqrt{\log(n+2)})}\operatorname{poly}(n,\log(1/\varepsilon)).
$$

Die Laufzeitaussage stützt sich auf das externe Zähltheorem und dessen Anwendung auf arithmetische Netze. Die folgende Herleitung zeigt die zusätzliche Reduktion. Das Verfahren darf im Fehlerfall eine spätere Primzahl oder einen expliziten Fehlschlag liefern. Die numerische Kontrolle verwendet einen Referenzzähler durch Aufzählung. [Anthropic, Zählalgorithmus und Lean-Entwicklung](https://github.com/anthropics/formal-math/blob/main/eth/README.md) · [Tulsyan, arithmetische Netze für Primzahlparität](https://hexagonmath.org/pdf/2611.00116v1)

## Parität für arithmetisch gefilterte Primzahlen

Für $m\ge1$ sei $\tau_<(m)$ die Anzahl der Faktorpaare $ab=m$ mit $1\le a<b$. Setze $C_0(m)=1$ und $C_{L+1}(m)=\sum_{d^2\mid m}C_L(d)$, wobei über positive $d$ summiert wird. Ist $m<2^{2^L}$, dann ist $C_L(m)$ genau dann ungerade, wenn $m$ quadratfrei ist. Für $L=0$ kommt nur $m=1$ infrage. Für den Induktionsschritt schreibe $m=st^2$ mit quadratfreiem $s$. Die zulässigen $d$ sind genau die Teiler von $t$. Nach Induktion zählen modulo zwei nur die quadratfreien davon, deren Anzahl $2^{\omega(t)}$ ist. Sie ist genau bei $t=1$ ungerade. Bei quadratfreiem $m>1$ hat man $\tau_<(m)=2^{\omega(m)-1}$, also ist dieses Gewicht genau für eine Primzahl ungerade. Für $m=1$ ist $\tau_<(m)=0$. Folglich ist $\tau_<(m)C_L(m)$ punktweise modulo zwei der Primzahlindikator. [Tulsyan, Satz 3.1 und Proposition 3.2](https://hexagonmath.org/pdf/2611.00116v1#page=3)

Wähle die Konstanten $u,v$ in $[0,2^{2n})$. Für $1\le k\le n+1$ verwenden wir den Filter

$$
h_{u,v,k}(m)
=\left\lfloor\frac{(um+v)\bmod 2^{2n}}{2^{2n-k}}\right\rfloor=0.
$$

Die gefilterte Primzahlparität in einem Intervall $[A,B]\subseteq[1,2^n-1]$ ist somit die Parität der Summe von $\tau_<(m)C_L(m)$ über die ausgewählten $m$. Die zusätzliche Bedingung lässt sich durch zwei eindeutig bestimmte natürliche Zahlen $q,r$ schreiben

$$
um+v=2^{2n}q+r,\qquad 0\le r<2^{2n-k}.
$$

Die Schranke macht $r$ zum eindeutigen euklidischen Rest. Wenn $m<2^n$ ist, hat $q$ höchstens $n$ Bits. Die Multiplikation hat höchstens $3n$ Ergebnisbits.

Das veröffentlichte Paritätsnetz zählt die Faktorpaare und Ketten mit Bereichen, deren Bitbreiten entlang der Kette geometrisch abnehmen. Man wählt $L=\lceil\log_2 n\rceil$, sodass $m<2^{2^L}$. Der Filter fügt in Tulsyans arithmetischer Beschreibung nur konstant viele Variablen, Produkte mit Konstanten, eine Gleichung mit konstant vielen Summanden und einen Vergleich gegen eine Konstante hinzu. Alle neuen Elemente liegen auf der obersten Ebene. Eine feste lineare Vergrößerung der Bitbreite genügt für die neuen Konstanten und die Rechnung $um+v$. Jede bisher gezählte Belegung hat genau eine Erweiterung, falls der Filter sie auswählt. Sonst hat sie keine Erweiterung.

Damit bleibt das in Proposition 4.1 verwendete Maß der Streuung pro Ebene konstant. Sowohl die Gesamtzahl der gemeinsam verwendeten Bits als auch der Kapazitätsterm $gP$ in dem dort gewählten Parameterschema bleiben $O(n)$. Die Konstruktion und Auswertung aus Abschnitten 2 und 4.4 gelten somit auch für die gefilterte Parität. Pro Filter benötigt der Zähler unter diesem importierten Theorem $2^{O(n/\sqrt{\log(n+2)})}$ Zeit. Das ist eine Anwendung der veröffentlichten Netzschranke. Eine eigene Lean-Prüfung der erweiterten Netzbeschreibung wurde hier nicht ausgeführt. [Tulsyan, importierter Satz 2.1 und Proposition 4.1](https://hexagonmath.org/pdf/2611.00116v1)

## Isolation durch eine einzige Multiplikation

Wähle $u,v$ unabhängig und gleichverteilt modulo $2^{2n}$. Für zwei verschiedene $m,m'<2^n$ schreibe $m'-m=2^j d$ mit ungeradem $d$ und $0\le j\le n-1$. Wegen des zufälligen $v$ ist $Y=um+v\bmod 2^{2n}$ gleichverteilt und unabhängig von $u$. Die Differenz $\Delta=u(m'-m)\bmod 2^{2n}$ ist gleichverteilt unter den Vielfachen von $2^j$. Fixiert man $Y$, ist daher $Y+\Delta\bmod 2^{2n}$ gleichverteilt in der Restklasse von $Y$ modulo $2^j$.

Die Intervalle, die die oberen $k$ Bits definieren, sind alle gleich lang und ihre Länge $2^{2n-k}$ ist ein Vielfaches von $2^j$, weil $k\le n+1$. Jede Restklasse modulo $2^j$ ist in jedem dieser Intervalle gleich oft vertreten. Daher sind $h(m)$ und $h(m')$ paarweise unabhängig und jeweils gleichverteilt auf $[0,2^k)$. Das ist die für den Isolationsschritt nötige Eigenschaft. [Valiant und Vazirani, randomisierte Isolation](https://ics.uci.edu/~vazirani/ValVaz.pdf)

Sei $S$ die Primzahlmenge des abgefragten Intervalls und $s=|S|>0$. Wähle gedanklich $k=\lceil\log_2 s\rceil+1$ und $D=2^k$. Dann $2s\le D<4s$. Für jedes feste $p\in S$ gilt

$$
\Pr\bigl(h(p)=0,\ h(p')\ne0\text{ für alle }p'\in S\setminus\{p\}\bigr)
\ge \frac1D-\frac{s-1}{D^2}.
$$

Die Ereignisse für verschiedene isolierte $p$ sind disjunkt. Deshalb ist die Wahrscheinlichkeit, dass genau eine Primzahl ausgewählt wird, mindestens $(s/D)(1-(s-1)/D)\ge1/8$. In diesem Fall meldet die gefilterte Parität eins.

Die Anzahl $s$ muss nicht bekannt sein. Das Verfahren testet alle $k$ von 1 bis $\lceil\log_2(B-A+1)\rceil+1$ und verwendet je $k$ jeweils $r_0$ unabhängige Paare $(u,v)$. Ein einziges Paritätsbit eins bestätigt eine nichtleere Primzahlmenge. Bei leerer Primzahlmenge sind alle Bits null. Eine nichtleere Menge wird mit Wahrscheinlichkeit höchstens $(7/8)^{r_0}$ übersehen.

## Binärsuche nach dem Nachfolger

Das Bertrandsche Postulat garantiert eine Primzahl in $[x+1,2x]$. Führe eine binäre Suche nach dem kleinsten $b$ mit einer Primzahl in $[x+1,b]$ durch. Für jeden Präfixtest werden frische Zufallsbits gewählt. Die Zahl der Präfixtests ist höchstens $n$. Mit

$$
r_0=\left\lceil\frac{\ln((n+1)/\varepsilon)}{\ln(8/7)}\right\rceil
$$

ist nach der Vereinigungsabschätzung die Wahrscheinlichkeit für mindestens einen falschen Präfixtest höchstens $\varepsilon$. Die Schranke gilt auch für adaptiv ausgewählte Intervalle, weil sie bedingt auf den bisherigen Ablauf für den aktuellen Test gilt. Sind alle Antworten korrekt, endet die Suche genau bei der nächsten Primzahl.

Ein falsch negatives Ergebnis kann die linke Suchgrenze zu weit nach rechts verschieben. Ein zu kleiner Endwert ist ausgeschlossen. Eine tatsächlich leere Präfixmenge liefert immer null, und jede positive Antwort setzt die rechte Grenze auf einen Wert, der mindestens so groß wie die gesuchte Primzahl ist. Am Ende prüft man den Kandidaten deterministisch auf Primalität, zum Beispiel mit dem Paritätszähler für das Singleton ohne wirksamen Filter. Falls der Kandidat zusammengesetzt ist, gibt das Verfahren einen Fehlschlag aus. Falls er prim ist, bestätigt diese Prüfung seine Primalität. Die Minimalität folgt mit der oben hergeleiteten Wahrscheinlichkeit.

Die Suche braucht $O(n^2\log(n/\varepsilon))$ gefilterte Zählaufrufe. Insbesondere ist die Laufzeit bei konstanter Fehlerschranke subexponentiell in der Bitlänge der vollständigen Eingabe. Die Aussage betrifft die **kleinste** Primzahl oberhalb von $x$ für jede Eingabe. Sie liefert keinen exakten Wert von $\pi(X)$.

## Deterministische Variante mit vorgegebenen Filtern

Für jede Bitlänge $n$ existiert eine gemeinsame Filterliste, die gleichzeitig für alle nichtleeren Primzahlintervalle in $[1,2^n-1]$ mindestens eine positive Parität liefert. Wähle dafür $16n$ unabhängige Paare $(u,v)$ je Filterbreite. Es gibt weniger als $2^{2n}$ Intervalle. Die Wahrscheinlichkeit, dass irgendein nichtleeres Intervall von allen Filtern verfehlt wird, ist nach der Vereinigungsabschätzung höchstens $2^{2n}(7/8)^{16n}<1$. Damit existiert eine Liste von insgesamt $O(n^3)$ Bits, mit der die Suche deterministisch und exakt zugleich die angegebene Laufzeit erreicht. Dieser Existenzbeweis gibt eine nichtuniforme Variante. Die schnelle deterministische Erzeugung solcher Listen für jede Bitlänge bleibt offen.

Ein allgemeiner Paritätszugriff auf eine unbekannte Teilmenge kann dieses Problem allein nicht deterministisch lösen. Schon für die Leerheitsentscheidung über Teilmengen eines Universums von $N$ Elementen sind im schlimmsten Fall $N$ beliebige Paritätsfragen nötig. Auf dem Pfad mit lauter Nullantworten bilden weniger als $N$ Fragen ein homogenes lineares Gleichungssystem über $\mathbb F_2$ mit nichttrivialem Kern. Eine entsprechende nichtleere Teilmenge liefert denselben Pfad wie die leere Menge. Der Existenzbeweis für Primzahlintervalle nutzt deren fest vorgegebene Familie.

## Numerische Kontrolle

[pim_phase11.py](pim_phase11.py) berechnet die gefilterte Parität durch Aufzählung der arithmetischen Zeugen und prüft sie getrennt gegen das Eratosthenes-Sieb. Für $n=3$ wurden die paarweise Unabhängigkeit und die Isolation für sämtliche 255 nichtleeren Teilmengen überprüft. Die kleinste beobachtete Isolationswahrscheinlichkeit betrug $25{,}49\,\%$. Alle 98.784 geprüften gefilterten Paritäten stimmten überein. Die Binärsuche lieferte mit festem Test-Seed für alle 127 Eingaben zwischen 2 und 128 den exakten Nachfolger. Erzwungene falsch negative Antworten führten wie vorgesehen zu einer späteren Primzahl oder zu einem Fehlschlag.

Ausführbar mit `python -B Forschungsdateien/pim_phase11.py`. Die Messung überprüft die Reduktion mit kleinen Eingaben. Der Referenzzähler ist keine Implementierung des asymptotisch schnellen Backends. Eine unabhängige Prüfung der Neuartigkeit der Anwendung und der erweiterten Netzbeschreibung steht aus.

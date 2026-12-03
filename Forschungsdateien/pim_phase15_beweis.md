# Exakte Primzahlzählung aus ungewichteten arithmetischen Zählabfragen

Die [Ramanujan-Reduktion aus Phase 14](pim_phase14_beweis.md) lässt sich mit dem ArithNet-Zähler von Tulsyan ausführen. Damit folgen die exakte Primzahlzählung und die deterministische Suche nach der unmittelbar nächsten Primzahl auch aus der Zählmaschine, die Tulsyan auf Anthronics Lean-Entwicklung aufbaut. Für $n$ Eingabebits bleibt die Zeit $2^{O(n/\sqrt{\ln(n+2)})}$. Die zweite Herleitung braucht OpenAIs Anhang D nicht. Sie benutzt ausschließlich ungewichtete Abfragen. Der Papierbeweis verwendet die Lean-geprüfte allgemeine ArithNet-Schnittstelle. [Phase 16](pim_phase16_beweis.md) formalisiert die Ausgabekorrektheit der Reduktion unter den angegebenen Schranken für die Koeffizienten und unter dem Vertrag für die Zählaufrufe. [Tulsyan, Theorem 3.1, Proposition 3.2 und Theorem 4.1](https://hexagonmath.org/pdf/2611.00115v2#page=4) · [ArithNet-Zählpaket](https://github.com/xennygrimmato/math/blob/b9ea3f1/lean-bridge-anthropic/bridge/EthFollowup/ModP/ArithPackage.lean) · [Turingmaschine für Zählabfragen](https://github.com/xennygrimmato/math/blob/b9ea3f1/lean-bridge-anthropic/bridge/EthFollowup/ModP/GRate.lean)

## Kleine Systeme für feste Reste

Für $x\ge2$ und eine obere Bitlänge $n$ betrachtet die Ramanujan-Darstellung von $J(x)=\sum_{p^j\le x}1/j$ die Zeugen $(d,v,a)$ mit $dv=m\le x$, $v\ge2$, $1\le a\le d$ und $\gcd(a,d)=1$. Das Gewicht ist $\cos(2\pi a/d)\ln v/\ln m$. Die Euklidische Division definiert $R=\lfloor2^P a/d\rfloor$. Die Gewichtspolynome werden nach den Bitlängen $\ell_v,\ell_m$ von $v,m$ gruppiert. [Identität und Inversion in Phase 14](pim_phase14_beweis.md#eine-gewichtete-summe-mit-wenigen-multiplikationsbedingungen)

Fixiere für eine Gruppe $G=(\ell_v,\ell_m)$ einen Primmodul $q$ und drei Reste $r_R,r_v,r_m$ zwischen $0$ und $q-1$. Ein Zählaufruf bekommt diese Parameter als **Konstanten**. Die natürlichen Variablen sind $d,v,m,a,b,k,R,U,Q_R,Q_v,Q_m$. Die sechs Gleichungen lauten

$$
\begin{aligned}
dv&=m,&
ab&=1+kd,&
dR+U&=2^P a,\\
R&=qQ_R+r_R,&
v&=qQ_v+r_v,&
m&=qQ_m+r_m .
\end{aligned}
$$

Die Vergleiche sind $d\ge1$, $v\ge2$, $m\le x$, $1\le a,b\le d$, $U<d$ und die zwei unteren und oberen Bitlängengrenzen. Die Potenz $2^P$ ist eine Konstante in einer Multiplikation. Jede Produktinstanz steht genau in einer Gleichung. Jede Gleichungsseite hat Koeffizientensumme höchstens zwei. Damit erfüllt die Beschreibung die Bedingungen von Desc.WFB mit elf Variablen, acht Produkten, sechs Gleichungen und zwölf Vergleichen. Es sind weder variable Koeffizienten in linearen Termen noch Potenzierung als primitive Operation nötig. [Formale Definition Desc.WFB](https://github.com/xennygrimmato/math/blob/b9ea3f1/lean/EthFollowup/ModP/ArithDesc.lean)

Die drei Quotienten und der Rest $U$ sind eindeutig. Der Repräsentant $b\in[1,d]$ ist genau dann vorhanden, wenn $a$ zu $d$ teilerfremd ist, und bestimmt $k$. Bei $d=1$ ist $a=b=1$, $k=0$ und $R=2^P$. Damit entsprechen die Lösungen bijektiv den gewichteten Zeugen mit den drei verlangten Resten. Alle Variablen und Konstanten haben $O(n)$ Bits, da $P=O(n)$ und $q$ polynomial in $n$ ist. Für die Bitbreite von ArithNet kann man deshalb einen festen linearen Zuschlag wählen. Das Eingabewort mit allen Konstanten und gleichmäßig kodierten Feldgrenzen hat $O(n)$ Bits. Man kann es bis zu dieser gewählten Breite auffüllen und als Größenparameter die gesamte Wortlänge nehmen. Der Leser ist für jedes Bitwort definiert und liefert stets eine wohlgeformte Beschreibung. Die Interpretation als Ramanujan-Zählung verwendet die gültigen Abfrageparameter.

Der generische Zähler aus Theorem 4.1 kann beide Abfragewörter leer lassen und den ersten Zählwert binär ausgeben. Seine Ausgabe hat $O(n)$ Bits. Tatsächlich gibt es weniger als $2^{2n}$ Zeugen insgesamt, denn für jedes $d$ stehen höchstens $d$ Einheiten und $x/d$ Kofaktoren zur Verfügung. Das prüft die Ausgabelängenbedingung ohne eine Annahme über die Primzahlverteilung. [ArithNet-Zählpaket und GR.queryM_TM](https://hexagonmath.org/pdf/2611.00115v2#page=5)

## Exakte Rekonstruktion der gewichteten Summe

Sei $F_G$ das nach Skalierung ganzzahlige Gewichtspolynom aus Phase 14. Wichtig ist nur, dass alle Gruppen auf denselben ganzzahligen Nenner gebracht werden. Für feste Reste ist $F_G(R,v-c_{\ell_v},m-c_{\ell_m})$ modulo $q$ konstant. Man multipliziert diesen bekannten Rest außerhalb des Zählers mit dem ganzzahligen Ergebnis der Abfrage. Summation über alle $q^3$ Restetripel und die höchstens $n^2$ Gruppen liefert den gesuchten ganzzahligen Zähler modulo $q$. Der chinesische Restsatz rekonstruiert ihn mit Vorzeichen, sobald das Produkt der Primmoduln seinen doppelten Betragsbound übersteigt. Die benötigten Primmoduln haben eine polynomiale Grenze, weil Zähler und Nenner nur polynomial viele Bits haben. Damit ist auch die Anzahl aller ungewichteten Abfragen polynomial in $n$. Pro Abfrage ist die Zeitschranke $2^{O(n/\sqrt{\ln(n+2)})}$, und die Vorverarbeitung sowie die exakte Rekonstruktion benötigen nur polynomialen Zusatzaufwand.

Das ergibt die gleiche Zeitklasse wie Phase 14. Für den Speicher folgt aus dieser Herleitung nur die Schranke der verwendeten Zählmaschine. Tulsyans Konstruktion garantiert keinen polynomialen Speicher. Der entsprechende Nachweis in Phase 14 verwendet weiterhin die Kontraktion aus OpenAIs Anhang D. [Tulsyan, Abschnitt 11](https://hexagonmath.org/pdf/2611.00115v2#page=10)

## Zertifizierte Koeffizienten und Rundung

Die Referenzrechnung [pim_phase15.py](pim_phase15.py) nutzt dyadische Intervalle mit ganzzahligen Endpunkten. Für die Koeffizienten gelten die folgenden expliziten Fehlerschranken. Pro Zeuge sei das Ziel $\delta=2^{-2n}/(64n)$ und pro Funktion $\epsilon=\delta/[16(n+2)]$. Für die Winkeldiskretisierung wählt man $7\cdot2^{-P}\le\epsilon$. Für den gemeinsamen Taylorgrad $K$ fordert man

$$
\max\left(
\frac{7^{K+1}}{(K+1)!},
3(n+1)(2/3)^{K+1},
9(2/3)^{K+1}
\right)\le\epsilon/2.
$$

Die erste Schranke ist der reelle Taylorrest für $\cos(2\pi z)$ auf $[0,1]$. Die logarithmischen Terme werden um $c_\ell=3\cdot2^{\ell-2}$ entwickelt. Das normierte Argument $z$ erfüllt $|z|\le 1/3$. Für $L(z)=\ln c_\ell+\ln(1+z)$ sei $L_k$ die Taylortrunkierung vom Grad $k$. Die geometrische Summe der ausgelassenen Terme liefert $|L(z)-L_k(z)|\le(3/2)(1/3)^{k+1}$.

Schreibe $L_j^{\ast}$ für den Koeffizienten von $z^j$ in $L$. Die Kehrwertrekursion setzt $a_0=1/L_0^{\ast}$ und $a_k=-\sum_{i<k}a_iL_{k-i}^{\ast}/L_0^{\ast}$. Aus $L_0^{\ast}=\ln c_\ell>1$ und $|L_j^{\ast}|\le1$ für $j>0$ folgt induktiv $|a_k|\le2^k$. Für $A_K(z)=\sum_{i=0}^K a_i z^i$ ergibt die endliche Faltung
$$
A_K(z)L(z)-1=\sum_{i=0}^K a_i z^i\bigl(L(z)-L_{K-i}(z)\bigr).
$$
Die Summe rechts hat Betrag höchstens $(3/2)(1/3)^{K+1}\sum_{i=0}^K2^i\le(3/2)(2/3)^{K+1}$. Da $c_\ell(1+z)\ge2$ gilt, ist $L(z)\ge\ln2>1/2$. Division durch $L(z)$ gibt den Kehrwertrest $3(2/3)^{K+1}$. Die gewählten Schranken für $K$ decken diese beiden geometrischen Reste ab.

Wähle $B$ so, dass $(K+1)2^{-B}\le\epsilon/2$. Berechne enge Intervalle für die **normierten** Koeffizienten. Die Reihen für $\arctan(1/5)$ und $\arctan(1/239)$ geben über Machins Formel ein Intervall für $\pi$. Die positiven Reihen für $2\operatorname{artanh}(1/3)$ und $2\operatorname{artanh}(1/5)$ liefern $\ln2$ und $\ln(3/2)$. Bei $p$ Termen und einem dyadischen Raster $2^{-p}$ sind die jeweiligen Restbeträge höchstens eine Rastereinheit. Die Addition, Multiplikation und Division runden die beiden Intervallgrenzen nach außen. Die Kehrwertreihe entsteht aus der Koeffizientenrekursion für das Produkt mit der Logarithmusreihe. Ein skalierter Koeffizient wird nur gerundet, wenn sein gesamtes Intervall höchstens eins vom gewählten Integer entfernt ist. Alle drei Funktionen weichen dann nach Taylorabbruch und Koeffizientenrundung um höchstens $\epsilon$ ab.

Sei $D_f$ die Nennerbasis $2^P$, $c_{\ell_v}$ oder $c_{\ell_m}$. Aus gerundeten Koeffizienten $a_i$ entsteht das ganzzahlige Polynom $\sum_{i=0}^K a_i X^iD_f^{K-i}$ mit Nenner $2^B D_f^K$. Für das Produkt über die drei Funktionen ist

$$
H=2^{3B+(P+2n-4)K}3^{2K}
$$

ein gemeinsamer Nenner über alle Gruppen. Der nötige Faktor für Gruppe $G$ ist $2^{(2n-\ell_v-\ell_m)K}$. Es gilt $P,B,K=O(n)$. Die arithmetischen Größen haben daher polynomial viele Bits. Für die Intervallrekursion genügt polynomiale Präzision. Die exakten Kehrwertkoeffizienten erfüllen $|a_j|\le2^j$. Die lineare Rekursion für den Kehrwert hat $K$ Stufen. Auf jeder Stufe werden höchstens $K$ Produkte mit beschränkten Logarithmuskoeffizienten addiert und durch einen konstanten Term größer als eins dividiert. Eine grobe Fehlerverstärkung von höchstens $2^{O(K\log(K+2))}$ lässt sich durch entsprechend mehr dyadische Stellen auffangen.

Die Wahl von $P$, $K$ und $B$ lässt sich mit ganzzahligen Vergleichen ausführen. Beim Kosinusrest ist das Verhältnis zweier aufeinanderfolgender Schranken ab $K+2\ge14$ höchstens $1/2$. Die beiden anderen Reste fallen geometrisch. Da $\log(1/\epsilon)=O(n)$ gilt, reichen linear viele Schritte für alle drei Parameter.

Für eine explizite Abschätzung der Intervallpräzision schreibe $L_0=\ln c_\ell$ und $L_j=(-1)^{j+1}/j$ für $j>0$. Die exakten Kehrwertkoeffizienten erfüllen $a_0=1/L_0$ und $a_k=-\sum_{j=1}^k L_j a_{k-j}/L_0$. Die Faltungsrekursion liefert $|a_j|\le2^j$. Sei $\eta=2^{-p}$ die Rastereinheit und $E_k$ die größte Abweichung eines Intervallendpunkts vom exakten Koeffizienten bis Grad $k$. Die Eingangswerte haben Abweichung $O(pn\eta)$, weil die Reihen $O(p)$ Terme und die Logarithmuszentren einen Faktor höchstens $n$ verwenden. Für hinreichendes $p$ liegt das ganze Intervall für $L_0$ über eins. Solange $E_{k-1}\le1$ gilt, ändert jede Multiplikation in der Rekursion ihren exakten Wert höchstens um $2E_{k-1}+O(2^Kpn\eta)$. Das Dividieren durch das Intervall für $L_0$ trägt zusätzlich höchstens $O(K2^Kpn\eta)$ bei. Außenrundungen addieren höchstens $O(K\eta)$. Damit gilt $E_k\le (2K+1)E_{k-1}+O(K2^Kpn\eta)$. Für $p$ von polynomialer Größe wird bereits $E_k<2^{-B-2}$ für alle $k\le K$ erreicht. Dieselbe Präzision genügt für die Potenzen und Fakultätsnenner der Kosinuskoeffizienten. Das rechtfertigt die Präzisionssuche durch sukzessives Vergrößern von $p$, einschließlich ihrer Terminierung.

Die drei Faktorfehler tragen zusammen höchstens $(4n+6)\epsilon$ pro Zeuge bei. Dazu kommt höchstens $\epsilon$ aus der Winkeldiskretisierung, da $\ln v/\ln m\le1$. Die Summe bleibt kleiner als $\delta$. Über alle Zeugen ergibt das einen Fehler von höchstens $1/(64n)$ für $J(x)$. Bei unverändertem $n$ darf man dasselbe Schema für alle ganzzahligen Wurzeln von $x$ anwenden. Die endliche Möbius-Inversion aus Phase 14 hat höchstens $n$ Terme und Gesamtfehler höchstens $1/64$. Das resultierende rationale Intervall enthält damit genau einen ganzzahligen Wert, nämlich $\pi(x)$. Dieselbe Auswertung und Bertrands Postulat liefern den Primzahlnachfolger durch Binärsuche. [Endliche Möbius-Inversion](pim_phase14_beweis.md#exakte-primzahlanzahl-und-primzahlnachfolger)

## Uniformer Algorithmus und Vergleichsmaßstab

Für die CRT-Rekonstruktion gilt $|A_x|\le 2x^2H\le 2^{2n+1}H$ für den skalierten Zähler $A_x$. Es gibt höchstens $x^2$ Zeugen. Das exakte Gewicht jedes Zeugen liegt betragsmäßig bei höchstens eins und die Abweichung des approximierten Gewichts ist kleiner als eins. Die Primmoduln werden ab $2$ aufsteigend erzeugt, bis ihr Produkt größer als $2^{2n+2}H$ ist. Die Anzahl der benötigten Bits ist $O(n^2)$. Chebyshevs untere Schranke $\pi(Y)\gg Y/\ln Y$ garantiert genügend Primmoduln unter $Y=O(n^3)$. Ein Sieb bis $Y$ genügt für diese Moduln.

Jede der höchstens $n$ ganzzahligen Wurzeln für die Möbius-Inversion entsteht durch Binärsuche mit Vergleich $z^j\le x$. Potenzieren durch Quadrieren verwendet hier nur Zahlen mit polynomial vielen Bits. Der Möbius-Wert für $j\le n$ lässt sich durch Probedivision bestimmen. Die Zählabfragen werden durch Schleifen über Bitlängen, Primmoduln und die drei Reste erzeugt. Außerhalb der Zählmaschine bleiben alle Schleifen und arithmetischen Zahlenlängen polynomial in $n$. Für die Suche nach dem Primzahlnachfolger sind höchstens $O(n)$ weitere Aufrufe der Präfixzählung nötig, weil Bertrands Postulat die Suche auf $[x+1,2x]$ begrenzt.

Die hergeleitete obere Schranke ist $x^{o(1)}$. Sie liegt unter jeder festen positiven Potenz von $x$. Damit ist auch der Vergleich mit einer Siebsuche bis $2x$, die mindestens linear viele Positionen verarbeitet, asymptotisch strikt. Für den Vergleich mit dem analytischen Primzahlzählverfahren von Lagarias und Odlyzko dient dessen garantierte obere Schranke $O(x^{1/2+\varepsilon})$. [Lagarias und Odlyzko, Computing $\pi(x)$](https://websites.umich.edu/lagarias/doc/compute.pdf)

## Reproduzierte Kontrollen

Mit der Referenzauflistung der Zeugen wurden $\pi(x)$ für alle 129 Werte von $0$ bis $128$ gegen ein separates Sieb geprüft. Die größte beobachtete Abweichung in $J$ betrug $3{,}840\cdot10^{-9}$. Für $x=24$ stimmten 8.048 feste Restabfragen für die Moduln $2,3,5,7$ mit einer Aufzählung über das modulare Inverse überein. Die vollständige Rekonstruktion desselben skalierten Zählers aus 363 Primresten stimmte exakt mit der direkten ganzzahligen Summe überein. Die Kommandozeile lieferte für $x=1009$ die Anzahl 169 und den Nachfolger 1013.

Die Referenz läuft mit `python -B Forschungsdateien/pim_phase15.py` oder mit einer einzelnen Zahl als Argument. Sie führt den schnellen Lean-Zähler nicht aus. Die geprüfte Rechnerfassung betrifft die arithmetische Identität, die Restklassengruppierung, die Fehlerrechnung und die exakte Rekonstruktion. Den Stand der Lean-Formalisierung dokumentiert [Phase 16](pim_phase16_beweis.md). Die Prüfung der vollständigen Zählmaschine und eine unabhängige Prüfung des gesamten Beweises stehen aus.

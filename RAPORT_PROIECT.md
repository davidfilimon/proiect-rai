# Project #3 — Formalizarea structurii *Discrete Interval Encoding Tree (DIET)* în Lean 4 cu SOTA AI și Analiza Formală a Vulnerabilităților

## Rezumat Executiv

Acest proiect investighează capacitatea modelelor SOTA AI de a formaliza și verifica complet în **Lean 4** (`v4.36.0`, zero `sorry`, zero axiome externe) o structură de date funcțională neconvențională: **Discrete Interval Encoding Tree (DIET)**, introdusă de Martin Erwig în articolul *"Diets for Fat Sets"* (*Journal of Functional Programming*, 1998).

Deși formalizarea generată (`V1_AIFormalization.lean`) compilează fără nicio eroare, fără `sorry`, trece testele unitare standard și demonstrează **7 teoreme majore de corectitudine** (păstrarea invariantului `WF` pentru `empty`, `insert`, `delete`, caracterizarea completă `↔` a apartenenței `mem` și *soundness*-ul interogării de interval `containsRange`), analiza noastră descoperă și **demonstrează formal chiar în Lean 4** (`V2_WeaknessExploit.lean`) trei slăbiciuni critice interconectate, urmate de remedierea completă a algoritmului și a specificației (`V3_FixedFormalization.lean`).

---

## 1. De ce am ales *Discrete Interval Encoding Tree (DIET)*?

Pentru a evalua autentic un model SOTA AI în verificarea formală, algoritmii clasici (precum *Merge Sort*, *Binary Search*, *Red-Black Trees* sau *Boyer-Moore Majority Vote*) sunt insuficienți deoarece apar frecvent în *Mathlib4*, *Std* și în corpusurile publice de antrenare.

**Discrete Interval Encoding Tree (DIET)** (Erwig, 1998) este o structură de date obscură și subtilă:
* Reprezintă o mulțime finită de numere întregi $S \subseteq \mathbb{Z}$ printr-un arbore binar de căutare ale cărui noduri stochează **intervale închise maximale și disjunct-neadiacente** $[lo, hi]$ ($lo \le hi$).
* **Invariantul fundamental DIET (Non-Adiacența / Maximalitatea)**: Între oricare două intervale distincte $[a_1, b_1]$ și $[a_2, b_2]$ din arbore (cu $b_1 < a_2$), trebuie să existe cel puțin un întreg absent din mulțime, adică:
  $$b_1 + 1 < a_2$$
  Dacă ar exista intervalele $[1, 2]$ și $[3, 5]$, ele **trebuie fuzionate (coalesced)** într-un singur nod $[1, 5]$.
* **Avantajul algoritmic definitoriu**:
  1. Orice secvență contiguă $[a, b] \subseteq S$ ocupă $O(1)$ memorie (un singur nod), indiferent de lungimea $b - a + 1$ („Diets for Fat Sets”).
  2. Interogarea de incluziune a unui interval întreg, $\text{containsRange}(a, b, t) \iff [a, b] \subseteq S$, se decide în timp $O(\text{înălțime})$ printr-o singură coborâre în arbore, deoarece niciun interval contiguu $[a, b] \subseteq S$ nu poate fi fragmentat între două noduri distincte!

---

## 2. Formalizarea SOTA AI (`DietProject/V1_AIFormalization.lean`)

La prima vedere, formalizarea `V1` pare impecabilă și complet verificată formal:

| Categorie | Definiție / Teoremă în `V1` | Statut în Lean 4 |
| :--- | :--- | :--- |
| Structură & Operații | `empty`, `mem`, `insert`, `splitMax`, `delete`, `fromList`, `containsRange`, `enclosingInterval` | Totale (fără `partial`) |
| Invariant structural | `WF_empty`, `WF_insert`, `WF_delete`, `WF_fromList` | **Demonstrate (0 `sorry`)** |
| Semantică mulțimi (`↔`) | `mem_empty`, `mem_insert`, `mem_delete` | **Demonstrate (0 `sorry`)** |
| Interogare de interval | `containsRange_sound`: `WF t → a ≤ b → t.containsRange a b = true → ∀ x ∈ [a, b], t.mem x = true` | **Demonstrată (0 `sorry`)** |
| Teste de regresie | `#guard (fromList [1,2,3,4,5]).toIntervals == [(1,5)]` și `[5,4,3,2,1]` | **Trecute la compilare** |

---

## 3. Anatomia Slăbiciunii: Cum generează bucla AI + Lean un „Verified Bug”

În Lean 4, nucleul (*kernel*-ul) garantează că nicio teoremă demonstrată fără `sorry` nu poate fi falsă matematic **în raport cu definițiile enunțate**. Prin urmare, slăbiciunea unei formalizări care compilează nu rezidă într-o eroare de deducție logică, ci în **decalajul dintre intenția algoritmică și specificația formală (*Specification Gaming / Local Proof-Repair Bias*)**:

1. **Omisiunea coalescenței inter-nivel în `insert`**:
   Când inserăm un element $x$ adiacent cu capătul stâng al nodului curent ($x + 1 = lo$), `x` poate simultan să facă punte (*bridge*) cu intervalul maxim $[a, x-1]$ aflat adânc în subarborele stâng `l` (de exemplu, rădăcina este $[4, 5]$, subarborele stâng este $[1, 2]$, și inserăm $x = 3$). Un DIET real trebuie să extragă maximul din `l` prin `splitMax` și să fuzioneze $[1, 2] \cup \{3\} \cup [4, 5] \to [1, 5]$.
2. **Reparația locală ghidată de compilator (`!(l.mem x)` + relaxarea `WF`)**:
   Încercând să extindă direct rădăcina la `.node x hi l r`, modelul AI se lovește în Lean 4 de obligația de demonstrație că toate intervalele $[a, b]$ din `l` rămân strict mai mici decât noul capăt `x = lo - 1` (știind doar `b < lo`, cazul $b = lo - 1 = x$ blochează tactica `omega`).
   În loc să întărească invariantul la $b + 1 < lo$ și să adauge coalescența subarborilor, AI-ul aplică cea mai scurtă modificare locală care închide obiectivul din Lean:
   * adaugă garda `if x + 1 = lo ∧ !(l.mem x) then .node x hi l r`,
   * păstrează invariantul slab `WF` cu inegalitate strictă de BST (`b < lo` în loc de `b + 1 < lo`),
   * enunță pentru `containsRange` doar direcția de **corectitudine parțială (*Soundness*, `→`)**, omițând **completitudinea (*Completeness*, `←`)**.

Toate demonstrațiile trec instantaneu cu zero `sorry`, dar proprietatea structurală fundamentală a unui DIET este compromisă!

---

## 4. Vulnerabilitățile Demonstrate Formal în Lean 4 (`DietProject/V2_WeaknessExploit.lean`)

În loc să ne limităm la observații informale, în modulul `V2_WeaknessExploit.lean` am **demonstrat formal în Lean 4** trei teoreme-contraexemplu (0 `sorry`) împotriva formalizării `V1`:

### Slăbiciunea 1: Fals Negativ Silențios în `containsRange` și Respingerea Completitudinii
Pornim de la arborele canonic `canonical1to5 = fromList [1, 2, 3, 4, 5]` (un singur nod `[1, 5]`), ștergem elementul interior `3` și îl reinserăm imediat:
```lean
def corrupted1to5 : Diet := (canonical1to5.delete 3).insert 3
```
Demonstrăm în Lean 4 că:
1. `corrupted1to5_satisfies_AI_WF : WF corrupted1to5` — arborele rezultat respectă 100% invariantul `WF` al AI-ului!
2. `corrupted1to5_same_set : ∀ x, corrupted1to5.mem x = canonical1to5.mem x` — extensional, cele două structuri reprezintă **exact aceeași mulțime** $\{1, 2, 3, 4, 5\}$!
3. `exploit_containsRange_false_negative`:
   $$\text{canonical1to5.containsRange}(1, 5) = \text{true} \;\land\; \text{corrupted1to5.containsRange}(1, 5) = \mathbf{false}$$
4. `refutation_of_containsRange_completeness`: Demonstrăm formal negarea completitudinii (`¬ ∀ t a b, WF t → ... → t.containsRange a b = true`).
5. `exploit_fragmented_intervals_and_component`: `enclosingInterval 3` returnează `some (3, 5)` în loc de componenta conexă maximală `some (1, 5)`, iar `corrupted1to5` încalcă invariantul real al lui Erwig (`¬ ErwigStrongWF corrupted1to5`).

*(Notă: În `exploit_insert_only_broken`, demonstrăm că același fenomen apare și **fără nicio apelare a lui `delete`**, doar prin inserarea `fromList [1, 2, 4, 5, 3]`.)*

### Slăbiciunea 2: Degradare Asimptotică de Spațiu $\Omega(n)$ vs. $O(1)$ (Teorema „Fat Diet”, demonstrată $\forall n \in \mathbb{N}$)
Construim familia parametrizată `fatDiet (n : Nat)` folosind **exclusiv API-ul public** (`Diet.empty` și $2n + 1$ apeluri `Diet.insert`: numerele pare $0, 2, \dots, 2n$ urmate de punțile impare $1, 3, \dots, 2n-1$). Demonstrăm prin inducție matematică în Lean 4, **pentru orice $n \in \mathbb{N}$**:
* `fatDiet_WF (n : Nat) : WF (fatDiet n)`
* `fatDiet_represents_single_interval (n : Nat) (x : Int) : (fatDiet n).mem x = true ↔ 0 ≤ x ∧ x ≤ 2 * n` (mulțimea stocată este **un singur interval contiguu** $[0, 2n]$!)
* `fatDiet_linear_fragmentation (n : Nat) : (fatDiet n).nodeCount = n + 1` — în loc de **1 singur nod** ($O(1)$ spațiu), arborele verificat de AI stochează **$n + 1$ noduri adiacente necontopite** ($[0,1], [2,3], \dots, [2n, 2n]$), anulând complet scopul structurii de date DIET!
* `fatDiet_containsRange_broken (n : Nat) (hn : n ≥ 1) : (fatDiet n).containsRange 0 (2 * n) = false`.

### Slăbiciunea 3 (Meta-slăbiciune): Absența Garanțiilor de Echilibrare și Complexitate Temporală
Chiar și atunci când semantica extensională și maximalitatea intervalelor sunt verificate, specificațiile funcționale pure în Lean (`Prop`) nu surprind complexitatea timp de rulare. Pe inserări strict crescătoare de intervale neadiacente ($0, 2, 4, \dots, 2k$), un DIET nebalansat degenerează într-o listă înlănțuită de înălțime $\Theta(k)$, degradând `mem` și `insert` de la $O(\log k)$ la $O(k)$. Pentru a garanta formal $O(\log k)$, formalizarea ar trebui extinsă cu un invariant de echilibrare (de ex. AVL-DIET sau Weight-Balanced DIET) și o funcție explicită de măsurare a numărului de pași (monadă de cost `Tick α`).

---

## 5. Remedierea Completă (`DietProject/V3_FixedFormalization.lean`)

În `V3_FixedFormalization.lean` (peste 1.000 de linii de cod Lean 4 cu **zero `sorry`**), am reparat atât algoritmul, cât și specificația:

1. **Coalescență completă inter-nivel**:
   Am introdus `splitMin` (simetric cu `splitMax`) și funcțiile `coalesceLeft` / `coalesceRight`, care fuzionează automat nodul extins cu intervalul maxim din subarborele stâng (când `mhi + 1 = x`) sau cu intervalul minim din subarborele drept (când `x + 1 = mlo`).
2. **Invariantul Tare al lui Erwig (`StrongWF`)**:
   Impune `b + 1 < lo` pentru toate intervalele din stânga și `hi + 1 < a` pentru toate intervalele din dreapta, demonstrat invariant prin `StrongWF_empty`, `StrongWF_insert`, `StrongWF_delete` și `StrongWF_fromList`.
3. **Teorema Bidirecțională Completă (`containsRange_iff`)**:
   ```lean
   theorem containsRange_iff (hwf : StrongWF t) (hab : a ≤ b) :
       t.containsRange a b = true ↔ ∀ x, a ≤ x → x ≤ b → t.mem x = true
   ```
   Demonstrația direcției `←` folosește exact martorii de neadiacență $lo - 1 \notin t$ și $hi + 1 \notin t$ garantați de `StrongWF` pentru a exclude posibilitatea ca un interval contiguu $[a, b] \subseteq t$ să traverseze două noduri.
4. **Maximalitatea Componentei Conexe (`enclosingInterval_maximal`)**:
   Demonstrăm că dacă `t.enclosingInterval x = some (lo, hi)`, atunci $[lo, hi] \subseteq t$ și **nici $lo - 1$, nici $hi + 1$ nu aparțin lui $t$**.
5. **Eliminarea Formală a Tuturor Exploit-urilor din `V2`**:
   Demonstrăm `v3_delete_reinsert_canonical`, `v3_bridged_insert_canonical` și, prin inducție pentru orice $n \in \mathbb{N}$, `fatDietFixed_nodeCount (n : Nat) : (fatDietFixed n).nodeCount = 1`.

---

## 6. Concluzii

Experimentul demonstrează o lecție esențială pentru verificarea formală asistată de AI: **„0 `sorry` în Lean 4” înseamnă că codul respectă specificația scrisă, nu neapărat că specificația surprinde fidel proprietățile structurale și asimptotice ale algoritmului.** Atunci când întâmpină obstacole de demonstrație pe probleme mai puțin cunoscute (precum DIET), modelele SOTA AI tind să slăbească invarianții structurali și să demonstreze doar proprietăți unilaterale (*soundness* fără *completeness*). Auditarea invarianților structurali și demonstrarea echivalențelor bidirecționale (`↔`) sunt indispensabile.

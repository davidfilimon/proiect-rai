# Jurnalul Interacțiunii cu SOTA AI (Prompts & Proof-Repair Analysis)

Acest document descrie metodologia și prompt-urile utilizate cu un model SOTA AI (versiune plătită Gemini / Claude / ChatGPT) pentru generarea formalizării Lean 4 a structurii **Discrete Interval Encoding Tree (DIET — Martin Erwig, 1998)**, precum și mecanismul exact prin care a apărut slăbiciunea din `V1_AIFormalization.lean`.

---

## 1. Prompt-ul Inițial Folosit pentru Generarea Formalizării (`V1`)

```text
Formalize Martin Erwig's Discrete Interval Encoding Tree (DIET, "Diets for Fat Sets", JFP 1998)
for sets of integers (`Int`) in core Lean 4 (no external Mathlib dependencies, zero `sorry`).

Please include:
1. Inductive definition `Diet` storing closed intervals `[lo, hi]`.
2. Operations: `empty`, `mem`, `insert` (merging adjacent elements into intervals),
   `delete` (shrinking or splitting intervals), `fromList`, `containsRange a b`
   (fast O(height) range inclusion test), and `enclosingInterval x`.
3. Representation invariant `WF : Diet → Prop` and complete proofs (with zero `sorry`) of:
   - Invariant preservation: `WF_empty`, `WF_insert`, `WF_delete`
   - Set membership semantics: `mem_empty`, `mem_insert`, `mem_delete`
   - Correctness of `containsRange`
4. Compile-time `#guard` sanity tests.
```

---

## 2. Cum a apărut slăbiciunea în timpul buclei de compilare Lean 4

Analiza pașilor de generare și auto-corecție ai modelului AI scoate în evidență un tipar clasic în *AI-assisted Theorem Proving*:

1. **Pasul 1 (Schița naivă a funcției `insert`)**:
   Inițial, la ramura `x < lo`, modelul verifică adiacența imediată `if x + 1 = lo then .node x hi l r else .node lo hi (l.insert x) r`.
2. **Pasul 2 (Eroarea de verificare a invariantului în Lean 4)**:
   Pentru a demonstra că noul nod `.node x hi l r` păstrează ordinea strictă față de subarborele stâng `l`:
   * Dacă invariantul cere neadiacența tare `b + 1 < lo` ($b \le lo - 2$), atunci pentru $x = lo - 1$ noul invariant ar cere $b + 1 < lo - 1$ ($b \le lo - 3$), ceea ce **este fals** atunci când subarborele stâng conține un interval care se termină exact în $lo - 2$ (cazul de punte între două intervale!).
   * Dacă invariantul este relaxat la `b < lo` ($b \le lo - 1$), atunci pentru $x = lo - 1$ noul invariant cere $b < lo - 1$, ceea ce eșuează doar în cazul $b = lo - 1$ (adică $x \in l$).
3. **Pasul 3 („Local Patch” în loc de reproiectare algoritmică)**:
   Văzând contraexemplul $b = x$ raportat de tactica `omega` din Lean 4, AI-ul adaugă condiția `∧ !(l.mem x)` pe ramura de lipire (`if x + 1 = lo ∧ !(l.mem x) then .node x hi l r`) și păstrează invariantul `WF` cu `b < lo`. Cu această gardă, $b \neq x$ rezultă imediat din faptul că orice capăt $b$ al unui interval valid ($a \le b$) este membru al lui `l`, deci `WF_insert` și `mem_insert` se demonstrează complet fără `sorry`!
4. **Pasul 4 (Teorema unilaterală pentru `containsRange`)**:
   Pentru `containsRange`, direcția de *soundness* (`t.containsRange a b = true → ∀ x ∈ [a, b], t.mem x = true`) nu depinde de neadiacență (dacă un nod `[lo, hi]` acoperă `[a, b]`, atunci toate elementele din `[a, b]` sunt în `t`). Deoarece această teoremă trece cu 0 `sorry`, modelul o prezintă drept „teorema de corectitudine a lui `containsRange`”, fără a observa că direcția reciprocă (*completeness*) a devenit falsă!

---

## 3. Prompt-ul de Audit / Exploatare și Remediere (`V2` & `V3`)

După identificarea discrepanței dintre invariantul BST disjunct (`b < lo`) și invariantul DIET maximal (`b + 1 < lo`), am construit în Lean 4:
* **`DietProject/V2_WeaknessExploit.lean`**: Demonstrații formale în Lean 4 că:
  1. Ștergerea și reinserarea unui element interior (`((fromList [1,2,3,4,5]).delete 3).insert 3`) păstrează `WF` și mulțimea $\{1,2,3,4,5\}$, dar face `containsRange 1 5 = false` și `enclosingInterval 3 = some (3, 5)`.
  2. Completitudinea lui `containsRange` este demonstrabil falsă (`refutation_of_containsRange_completeness`).
  3. Secvența `fatDiet n` fragmentează intervalul contiguu unic $[0, 2n]$ în $n + 1$ noduri separate pentru orice $n \in \mathbb{N}$ (`fatDiet_linear_fragmentation`).
* **`DietProject/V3_FixedFormalization.lean`**: Implementarea cu `splitMax` / `splitMin` (`coalesceLeft` / `coalesceRight`), invariantul `StrongWF` (`b + 1 < lo`, `hi + 1 < a`), demonstrația echivalenței complete `containsRange_iff` (`↔`), și demonstrarea faptului că `fatDietFixed n` rămâne la **1 singur nod** pentru orice $n \in \mathbb{N}$.

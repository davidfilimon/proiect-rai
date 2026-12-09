# Project (Class) #3 — DIET Formalization & Weakness Analysis in Lean 4

Formalizarea completă în **Lean 4 (`v4.36.0`)** a structurii de date **Discrete Interval Encoding Tree (DIET)** (*Martin Erwig, "Diets for Fat Sets", Journal of Functional Programming, 1998*), împreună cu demonstrația formală în Lean 4 a slăbiciunilor formalizării generate de SOTA AI și varianta complet remediată.

Toate fișierele compilează în **Lean 4 pur** (fără dependențe externe grele, build în ~3 secunde) cu **ZERO `sorry`**.

---

## Structura Proiectului

* `DietProject/V1_AIFormalization.lean` — Formalizarea generată cu SOTA AI: implementare completă (`empty`, `mem`, `insert`, `delete`, `fromList`, `containsRange`, `enclosingInterval`) și **7 teoreme de corectitudine** demonstrate fără `sorry` (`WF_empty`, `WF_insert`, `WF_delete`, `mem_empty`, `mem_insert`, `mem_delete`, `containsRange_sound`).
* `DietProject/V2_WeaknessExploit.lean` — **Demonstrații formale ale vulnerabilităților** din `V1`:
  1. `exploit_containsRange_false_negative` & `refutation_of_containsRange_completeness`: după `delete 3` + `insert 3` pe `[1, 5]`, arborele rămâne `WF` și conține exact mulțimea `{1, 2, 3, 4, 5}`, dar `containsRange 1 5` returnează `false`!
  2. `exploit_fragmented_intervals_and_component` & `exploit_violates_ErwigStrongWF`: pierderea maximalității intervalelor și încălcarea invariantului neadiacent al lui Erwig (`b + 1 < lo`).
  3. `fatDiet_linear_fragmentation`: demonstrație prin inducție pentru **orice `n : Nat`** că un singur interval contiguu `[0, 2n]` ajunge să ocupe `n + 1` noduri ($\Omega(n)$) în loc de `1` nod ($O(1)$).
* `DietProject/V3_FixedFormalization.lean` — **Varianta reparată complet** (0 `sorry`): coalescență inter-nivel cu `splitMax` / `splitMin`, invariantul tare `StrongWF` (`b + 1 < lo`, `hi + 1 < a`), teorema bidirecțională completă `containsRange_iff` (`↔`), `enclosingInterval_maximal` și `fatDietFixed_nodeCount` ($\forall n, \text{nodeCount} = 1$).
* `Main.lean` — Demo executabil care afișează comparativ în terminal comportamentul `V1` vs. `V3` pe cele 3 exploit-uri.
* `RAPORT_PROIECT.md` — Raportul academic detaliat (motivație, analiza formalizării, anatomia slăbiciunii, teoremele contraexemplu și remedierea).
* `PROMPTS_LOG.md` — Prompt-urile folosite și analiza buclei de auto-reparare a erorilor din compilatorul Lean 4.

---

## Cum se compilează și se rulează

1. **Verificare completă a tuturor demonstrațiilor Lean 4**:
   ```bash
   lake build
   ```

2. **Rularea demonstrației comparative în terminal**:
   ```bash
   lake exe diet_demo
   ```
   *(sau direct `./.lake/build/bin/diet_demo` după `lake build`)*

3. **Verificare că nu există niciun `sorry` în cod**:
   ```bash
   grep -rn "sorry" DietProject/ Main.lean DietProject.lean
   ```

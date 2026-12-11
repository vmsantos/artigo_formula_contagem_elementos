# Formalização em Lean 4 da fórmula de contagem de elementos lineares

Este diretório verifica no Lean 4 + Mathlib os resultados do artigo do
repositório (o `README.md` da raiz) e revisa as hipóteses físicas da aplicação
ao rejunte.

## Como compilar

```sh
cd lean
lake exe cache get      # baixa o Mathlib já compilado
lake build              # verifica todas as provas
lake env lean Verificacao.lean   # lista os axiomas usados
```

A versão do Lean está em `lean-toolchain` e a do Mathlib em `lakefile.toml`.
O GitHub Actions (`.github/workflows/lean.yml`) roda esses passos a cada push
que mexe em `lean/`, e falha se houver `sorry`, `admit`, `native_decide` ou
`axiom` no código, ou se alguma prova depender de `sorryAx`.

## Resumo dos resultados

| Resultado | Situação |
|---|---|
| `F = 2xy + x + y` em `ℤ` | provado, sem hipóteses |
| `F = 2xy + x + y` em `ℕ` | **falso** em geral; vale se e só se `x ≤ y` |
| contagem `x(y+1)`, `y(x+1)`, `2xy + x + y` | provada a partir de uma definição combinatória dos segmentos |
| juntas internas `x(y−1) + y(x−1)` | provada; igual a `2xy − x − y` em `ℤ` só se `x, y ≥ 1` |
| total = internas + `2(x+y)` | provado para `x, y ≥ 1`; falso em grades degeneradas |
| `V = w·p·L·(2xy + x + y)` | definição do modelo do artigo; homogênea de grau 3 |
| margem `V·(1+m)` | `V ≤ V·(1+m)` se `V ≥ 0` e `m ≥ 0`; margens se compõem multiplicativamente |
| interseções das juntas | o modelo do artigo **subestima**: omite `p·w²·(x+1)(y+1)` |
| Seção 4.3 (elementos `a × b`) | álgebra certa, **modelo errado**: o resultado é uma área |
| exemplos 49, 178, 53,4 m, 0,00534 m³, 5,874 L | verificados exatamente |

## Arquivos

Legenda: **D** = definição (escolha de modelo), **H** = hipótese explícita,
**T** = teorema provado, **A** = aproximação física.

### `FormulaContagem/Identidade.lean` — Etapa A

* **D** `N x y = 2xy + x + y` em `ℕ`; `F x y` (a forma original) em `ℤ`.
* **T** `F_eq`: `F x y = 2xy + x + y` para todos os inteiros. Tática: `ring`,
  que normaliza os dois lados como polinômios (é o "expandir e cancelar" da
  Seção 3, feito pela máquina).
* **T** `Fnat_5_4`: escrita em `ℕ`, a forma original dá **50** no exemplo
  `5 × 4`, porque `4 − 5 = 0` em `ℕ`. Tática: `decide` (avalia a conta).
* **T** `Fnat_eq_iff`: em `ℕ` a identidade vale **se e só se** `x ≤ y`.
  A ida usa `nlinarith`: se `y < x`, a hipótese vira `x² + y² = 2xy`, o que
  contradiz `(x − y)² > 0`.
* **T** `NZ_quadrada`, `correcao`: uma leitura correta da forma original.
  `x² + x` é metade dos segmentos de uma grade quadrada `x × x`, e `(y − x)²` é
  quanto a média das grades `x × x` e `y × y` excede a grade `x × y`. A leitura
  da Seção 3.1 ("palitos se cada quadrado fosse independente") não confere:
  quadrados independentes dariam `4xy` palitos.

### `FormulaContagem/Contagem.lean` — Etapas B e C

* **D** vértices são pares `(i, j)` com `i ≤ x`, `j ≤ y`; um segmento é um par
  de vértices `(i, j) — (i+1, j)` (horizontal) ou `(i, j) — (i, j+1)` (vertical).
  Os segmentos são **conjuntos finitos** (`Finset`), e as fórmulas são teoremas
  sobre o tamanho desses conjuntos, não postulados.
* **T** `card_horizontais`, `card_verticais`: `x(y+1)` e `y(x+1)`. Prova:
  `Finset.card_nbij'` constrói uma bijeção com `{0..x−1} × {0..y}` (cada
  segmento horizontal ↔ seu extremo esquerdo); `simp` desdobra as definições e
  `omega` fecha as desigualdades lineares que sobram.
* **T** `card_segmentos`: `2xy + x + y`, somando as duas partes (que são
  disjuntas: `horizontais_disjoint_verticais`).
* **T** `F_eq_card`: a forma original `F` conta exatamente esses segmentos.
* **D** segmento interno: o ponto médio está no interior aberto do retângulo.
* **T** `card_segmentosInternos`: `x(y−1) + y(x−1)`.
* **T** `internos_nat`: em `ℕ`, isso é igual a `2xy − x − y` sempre, mas por
  coincidência da subtração truncada.
* **T** `card_segmentosInternos_int` (**H** `x, y ≥ 1`): em `ℤ`, é `2xy − x − y`.
  `internos_int_falha` mostra que sem a hipótese a fórmula dá `−3` para `0 × 3`.
* **T** `total_eq_internos_add_perimetro` (**H** `x, y ≥ 1`): total = internas
  + `2(x+y)`. `perimetro_falha_degenerada`: falha para `x = 0`.

### `FormulaContagem/Rejunte.lean` — Etapas D, E, F e o modelo geométrico

* **D/A** `comprimentoTotal L x y = L·N`: cada junta mede o lado da peça.
* **D/A** `volume w p L x y = w·p·comprimentoTotal`: **o modelo aproximado do
  artigo**, preservado sem mudanças. **T** `volume_eq` mostra que ele é
  `w·p·L·(2xy + x + y)`.
* **H** nas positividades: `0 < L`, `0 < w`, `0 < p` e `x + y > 0` aparecem só
  nos teoremas que precisam delas (`comprimentoTotal_pos`, `volume_pos`).
  As definições aceitam qualquer número real; o domínio físico é `x, y ≥ 1` e
  medidas positivas.
* **T** `comprimentoTotal_homog`, `volume_homog`: escalando todas as medidas por
  `k`, o comprimento escala por `k` e o volume por `k³`. É o substituto formal
  da análise dimensional (o Mathlib não tem um sistema de unidades).
* **D** `comMargem m V = V·(1+m)`. **T** `le_comMargem` (**H** `V ≥ 0`, `m ≥ 0`),
  `comMargem_pos` (**H** `m > −1`), `comMargem_lt` (margem negativa reduz),
  `comMargem_comMargem` (duas margens de 10% dão 21%).
* **D** (extensão) `areaRejunte`: área do painel com juntas de largura `w`
  também na borda, menos a área das peças.
  **T** `areaRejunte_eq`: `w·L·N + w²·(x+1)(y+1)`. O segundo termo são os
  quadradinhos `w × w` dos cruzamentos.
* **T** `volume_le_volumeReal`: com `L` = lado da peça, o modelo do artigo
  **não conta duas vezes** os cruzamentos; ele os **omite** e subestima.
* **T** `volumeEixos_eq`: se as juntas forem medidas de eixo a eixo (`L + w`),
  aí sim há dupla contagem, e o excesso é `p·w²·(xy − 1)`.
* **T** `areaRejunteInterno_eq` (**H** `x, y ≥ 1`): a mesma análise sem as
  juntas da borda.

### `FormulaContagem/NaoUnitario.lean` — revisão da Seção 4.3

* **T** `comprimentoArtigo_eq`: a simplificação
  `a·b·(2(X/a)(Y/b) + X/a + Y/b) = 2XY + bX + aY` está algebricamente certa.
* **T** `comprimentoArtigo_homog`: mas essa expressão tem grau 2 (é uma
  **área**). O fator `a·b` não deveria estar lá.
* **D/T** `comprimentoRetangular`: o comprimento correto, `a·x(y+1) + b·y(x+1)`,
  que em termos de `X = a·x`, `Y = b·y` é `XY(1/a + 1/b) + X + Y`
  (`comprimentoRetangular_XY`). Tem grau 1 (`comprimentoRetangular_homog`) e
  recupera `L·N` quando `a = b = L` (`comprimentoRetangular_quadrado`).
* **T** `contraexemplo`: um elemento `2 × 2` tem 8 de perímetro; o artigo dá 16.
* **T** `coincidem_unitario`: com `a = b = 1` as duas coincidem, o que explica
  por que o erro não aparece com elementos unitários.
* **A** (não formalizado) `x = X/a` exige que `a` divida `X` e ignora a largura
  das juntas.

### `FormulaContagem/Exemplos.lean` — Etapa G

Valores **exatos** (em `ℝ`, `0.3` é o racional `3/10`; `norm_num` faz a conta
com frações, sem ponto flutuante):

* grade `5 × 4`: 25 horizontais, 24 verticais, 49 no total, `F 5 4 = 49`;
* parede `10 × 8`: 178 segmentos, 53,4 m, 0,00534 m³, 5,34 L, 5,874 L com 10%;
* `ex_arredondamento`: o "≈ 5,87" do artigo é um arredondamento de 5,874;
* modelo geométrico: 0,005439 m³ (5,439 L), erro do artigo entre 1,8% e 1,9%,
  coberto pela margem de 10% (`ex_margem_cobre`);
* juntas medidas de eixo a eixo: 0,005518 m³;
* só internas: 142 segmentos, 0,00426 m³;
* treliça da Seção 4.2: 356 m.

### `Verificacao.lean`

Imprime os axiomas de que os teoremas principais dependem. O esperado é só
`propext`, `Classical.choice` e `Quot.sound`.

## Outras observações sobre o artigo

* Seção 4.2: "treliça com `x` vigas horizontais e `y` verticais" não confere
  com o modelo; ali `x` e `y` são números de **células** (há `y + 1` linhas
  de vigas horizontais e `x + 1` verticais).
* A fórmula do rejunte supõe peças quadradas, juntas na borda e profundidade
  constante. O arquivo `Rejunte.lean` separa o que é definição do modelo, o que
  é teorema e onde está a aproximação.
